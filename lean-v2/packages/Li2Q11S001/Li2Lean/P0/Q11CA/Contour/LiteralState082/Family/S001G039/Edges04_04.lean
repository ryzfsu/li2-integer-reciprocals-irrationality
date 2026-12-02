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
def q11EdgeS001G039082P04U : Rat := ((8265223531795627061939 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082P04LogArgument : Rat := ((68802575201124451621112756994907685342439721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082P04AtanArgument : Rat := ((201590817848673830779 : Rat) / 17049725550000000000)
theorem q11EdgeS001G039082P04U_exact : q11EdgeS001G039082X - pinnedEdge 4 = q11EdgeS001G039082P04U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (24 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (8265223531795627061939 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 4) = N3.frac (8265223531795627061939) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P04U = N3.frac (8265223531795627061939) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8265223531795627061939 : Int) * 5018636378809567805000 = (8265223531795627061939 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 4) = q11EdgeS001G039082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P04LogArgument_exact : q11EdgeS001G039082P04U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P04LogArgument := by
  have hBridge1 : q11EdgeS001G039082P04U = N3.frac (8265223531795627061939) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8265223531795627061939 : Int) * (8265223531795627061939 : Int) * (25186711102710811757916620610892518025000000 : Int) = (68313920030548178990110256994907685342439721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082P04U * q11EdgeS001G039082P04U) = N3.frac (68313920030548178990110256994907685342439721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04U ^ 2) = (q11EdgeS001G039082P04U * q11EdgeS001G039082P04U) := pow_two q11EdgeS001G039082P04U
  have hBridge8 : (q11EdgeS001G039082P04U ^ 2) = N3.frac (68313920030548178990110256994907685342439721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68313920030548178990110256994907685342439721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (68802575201124451621112756994907685342439721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P04U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (68802575201124451621112756994907685342439721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P04LogArgument = N3.frac (68802575201124451621112756994907685342439721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68802575201124451621112756994907685342439721 : Int) * 25186711102710811757916620610892518025000000 = (68802575201124451621112756994907685342439721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082P04U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P04AtanArgument_exact : q11EdgeS001G039082P04U / q11EdgeS001G039082Y = q11EdgeS001G039082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P04U = N3.frac (8265223531795627061939) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17049725550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8265223531795627061939 : Int) * 1003727275761913561 * (17049725550000000000 : Int) = (201590817848673830779 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P04U / q11EdgeS001G039082Y) = N3.frac (201590817848673830779) (17049725550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P04AtanArgument = N3.frac (201590817848673830779) (17049725550000000000) := rfl
  have hInt10 : (17049725550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17049725550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201590817848673830779 : Int) * 17049725550000000000 = (201590817848673830779 : Int) * 17049725550000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P04U / q11EdgeS001G039082Y) = q11EdgeS001G039082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P04LogK : Int := 2
def q11EdgeS001G039082P04LogDown : Rat := ((750884376547 : Rat) / 1099511627776)
def q11EdgeS001G039082P04LogUp : Rat := ((187721094137 : Rat) / 274877906944)
def q11EdgeS001G039082P04LogY : Rat := ((-348627251229 : Rat) / 1850396004323)
theorem q11EdgeS001G039082P04LogK_exact : logRed q11EdgeS001G039082P04LogArgument = q11EdgeS001G039082P04LogK := by
  have hBridge1 : q11EdgeS001G039082P04LogArgument = N3.frac (68802575201124451621112756994907685342439721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10170815210414912845505423738271696412550681 : Int) * 68802575201124451621112756994907685342439721 + (-27783630642271362745850549512314024900955564 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P04LogArgument.num = (68802575201124451621112756994907685342439721 : Int) ∧ q11EdgeS001G039082P04LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (10170815210414912845505423738271696412550681) (-27783630642271362745850549512314024900955564) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68802575201124451621112756994907685342439721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68802575201124451621112756994907685342439721 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68802575201124451621112756994907685342439721 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50373422205421623515833241221785036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68802575201124451621112756994907685342439721 : Int) * 1 * (50373422205421623515833241221785036050000000 : Int) = (68802575201124451621112756994907685342439721 : Int) * 25186711102710811757916620610892518025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P04LogArgument / pow2z (1 : Int)) = N3.frac (68802575201124451621112756994907685342439721) (50373422205421623515833241221785036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50373422205421623515833241221785036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50373422205421623515833241221785036049999999 rfl
  have hInt41 : (4 : Int) * 50373422205421623515833241221785036050000000 < (68802575201124451621112756994907685342439721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4914036781686860800005306097582911827319162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68802575201124451621112756994907685342439721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G039082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G039082P04LogDown_exact : rdn (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK) = q11EdgeS001G039082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogArgument = N3.frac (68802575201124451621112756994907685342439721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68802575201124451621112756994907685342439721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (68802575201124451621112756994907685342439721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK) = N3.frac (68802575201124451621112756994907685342439721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100746844410843247031666482443570072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750884376547 : Int) * 100746844410843247031666482443570072100000000 ≤ (68802575201124451621112756994907685342439721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55353313567054415833444556001974573169290496 rfl
  have hInt18 : (68802575201124451621112756994907685342439721 : Int) * 1099511627776 < ((750884376547 : Int)+1) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45393530843788831198221926441595498930709503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK)) = N3.frac (750884376547) 1099511627776 := root129_rdn_cert (750884376547 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P04LogDown = N3.frac (750884376547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750884376547 : Int) * 1099511627776 = (750884376547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK)) = q11EdgeS001G039082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P04LogUp_exact : rup (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK) = q11EdgeS001G039082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogArgument = N3.frac (68802575201124451621112756994907685342439721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68802575201124451621112756994907685342439721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (68802575201124451621112756994907685342439721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK) = N3.frac (68802575201124451621112756994907685342439721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100746844410843247031666482443570072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750884376548 : Int)-1) * 100746844410843247031666482443570072100000000 < (68802575201124451621112756994907685342439721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55353313567054415833444556001974573169290495 rfl
  have hInt18 : (68802575201124451621112756994907685342439721 : Int) * 1099511627776 ≤ (750884376548 : Int) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45393530843788831198221926441595498930709504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK)) = N3.frac (750884376548) 1099511627776 := root129_rup_cert (750884376548 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P04LogUp = N3.frac (187721094137) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750884376548 : Int) * 274877906944 = (187721094137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P04LogArgument / pow2z q11EdgeS001G039082P04LogK)) = q11EdgeS001G039082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P04LogY_exact : logCoordinate q11EdgeS001G039082P04LogDown = q11EdgeS001G039082P04LogY := by
  have hBridge1 : q11EdgeS001G039082P04LogDown = N3.frac (750884376547) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750884376547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348627251229 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P04LogDown - (1 : Rat)) = N3.frac (-348627251229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750884376547 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850396004323 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P04LogDown + (1 : Rat)) = N3.frac (1850396004323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348627251229 : Int) * 1099511627776 * (1850396004323 : Int) = (-348627251229 : Int) * 1099511627776 * (1850396004323 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P04LogDown - (1 : Rat)) / (q11EdgeS001G039082P04LogDown + (1 : Rat))) = N3.frac (-348627251229) (1850396004323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P04LogDown = ((q11EdgeS001G039082P04LogDown - (1 : Rat)) / (q11EdgeS001G039082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P04LogDown = N3.frac (-348627251229) (1850396004323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt23 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348627251229 : Int) * 1850396004323 = (-348627251229 : Int) * 1850396004323 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P04LogDown = q11EdgeS001G039082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P04LogH0 : Rat := ((183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428 : Rat) / 181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865)
def q11EdgeS001G039082P04LogH1 : Rat := ((54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929 : Rat) / 158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555)
def q11EdgeS001G039082P04LogH2 : Rat := ((3171451797611541939805118003432577979587247688372084988473443736066148760928 : Rat) / 15454281593604091157584246768526839097444581858000501018079704190152688586265)
def q11EdgeS001G039082P04LogH3 : Rat := ((132622744944797075970335883018317686328551691471335 : Rat) / 902712493315933391933875178865886035773023798542557)
def q11EdgeS001G039082P04LogH4 : Rat := ((38757487743655156719665588 : Rat) / 338972571908637859634144571)
def q11EdgeS001G039082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P04LogP1 : Rat := ((121540960299488282010441 : Rat) / 3423965372814523834688329)
def q11EdgeS001G039082P04LogP2 : Rat := ((14772205030521786698292689388285438304833014481 : Rat) / 11723538874232901193946430894362156308740568812241)
def q11EdgeS001G039082P04LogP3 : Rat := ((1795427985150549562322687883799832778564288033149161825136573146196121 : Rat) / 40140991152218418591127913684485296356998913916884418228778452441955035289)
def q11EdgeS001G039082P04LogP4 : Rat := ((218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361 : Rat) / 137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081)
def q11EdgeS001G039082P04LogP5 : Rat := ((26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201 : Rat) / 470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649)
def q11EdgeS001G039082P04LogP6 : Rat := ((3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641 : Rat) / 1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521)
theorem q11EdgeS001G039082P04LogH6_exact : hsum (q11EdgeS001G039082P04LogY ^ 2) 6 0 = q11EdgeS001G039082P04LogH6 := by
  have hBridge1 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt2 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge6 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge8 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P04LogH5_exact : hsum (q11EdgeS001G039082P04LogY ^ 2) 5 1 = q11EdgeS001G039082P04LogH5 := by
  have hBridge1 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt2 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge6 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge8 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121540960299488282010441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3423965372814523834688329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH6)) = q11EdgeS001G039082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 5 0 q11EdgeS001G039082P04LogH6 q11EdgeS001G039082P04LogH5 q11EdgeS001G039082P04LogH6_exact hBridge32
theorem q11EdgeS001G039082P04LogH4_exact : hsum (q11EdgeS001G039082P04LogY ^ 2) 4 2 = q11EdgeS001G039082P04LogH4 := by
  have hBridge1 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt2 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge6 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge8 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogH4 = N3.frac (38757487743655156719665588) (338972571908637859634144571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37663619100959762181571619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121540960299488282010441 : Int) * (1 : Int) * (37663619100959762181571619 : Int) = (121540960299488282010441 : Int) * 3423965372814523834688329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH5) = N3.frac (121540960299488282010441) (37663619100959762181571619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37663619100959762181571619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338972571908637859634144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37663619100959762181571619 + (121540960299488282010441 : Int) * 9) * (338972571908637859634144571 : Int) = (38757487743655156719665588 : Int) * 9 * 37663619100959762181571619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH5)) = N3.frac (38757487743655156719665588) (338972571908637859634144571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338972571908637859634144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338972571908637859634144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38757487743655156719665588 : Int) * 338972571908637859634144571 = (38757487743655156719665588 : Int) * 338972571908637859634144571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH5)) = q11EdgeS001G039082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 4 1 q11EdgeS001G039082P04LogH5 q11EdgeS001G039082P04LogH4 q11EdgeS001G039082P04LogH5_exact hBridge32
theorem q11EdgeS001G039082P04LogH3_exact : hsum (q11EdgeS001G039082P04LogY ^ 2) 3 3 = q11EdgeS001G039082P04LogH3 := by
  have hBridge1 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt2 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge6 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge8 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogH3 = N3.frac (132622744944797075970335883018317686328551691471335) (902712493315933391933875178865886035773023798542557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P04LogH4 = N3.frac (38757487743655156719665588) (338972571908637859634144571) := rfl
  have hInt19 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338972571908637859634144571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128958927616561913133410739837983719396146256934651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121540960299488282010441 : Int) * (38757487743655156719665588 : Int) * (128958927616561913133410739837983719396146256934651 : Int) = (523402475462166119560734740047709561772204933812 : Int) * 3423965372814523834688329 * 338972571908637859634144571 := rfl
  have hBridge23 : ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH4) = N3.frac (523402475462166119560734740047709561772204933812) (128958927616561913133410739837983719396146256934651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128958927616561913133410739837983719396146256934651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (902712493315933391933875178865886035773023798542557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128958927616561913133410739837983719396146256934651 + (523402475462166119560734740047709561772204933812 : Int) * 7) * (902712493315933391933875178865886035773023798542557 : Int) = (132622744944797075970335883018317686328551691471335 : Int) * 7 * 128958927616561913133410739837983719396146256934651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH4)) = N3.frac (132622744944797075970335883018317686328551691471335) (902712493315933391933875178865886035773023798542557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (902712493315933391933875178865886035773023798542557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (902712493315933391933875178865886035773023798542557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132622744944797075970335883018317686328551691471335 : Int) * 902712493315933391933875178865886035773023798542557 = (132622744944797075970335883018317686328551691471335 : Int) * 902712493315933391933875178865886035773023798542557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH4)) = q11EdgeS001G039082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 3 2 q11EdgeS001G039082P04LogH4 q11EdgeS001G039082P04LogH3 q11EdgeS001G039082P04LogH4_exact hBridge32
theorem q11EdgeS001G039082P04LogH2_exact : hsum (q11EdgeS001G039082P04LogY ^ 2) 2 4 = q11EdgeS001G039082P04LogH2 := by
  have hBridge1 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt2 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge6 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge8 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogH2 = N3.frac (3171451797611541939805118003432577979587247688372084988473443736066148760928) (15454281593604091157584246768526839097444581858000501018079704190152688586265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P04LogH3 = N3.frac (132622744944797075970335883018317686328551691471335) (902712493315933391933875178865886035773023798542557) := rfl
  have hInt19 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (902712493315933391933875178865886035773023798542557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3090856318720818231516849353705367819488916371600100203615940838030537717253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121540960299488282010441 : Int) * (132622744944797075970335883018317686328551691471335 : Int) * (3090856318720818231516849353705367819488916371600100203615940838030537717253 : Int) = (16119095778144741657653729945442032019666263354396956971500579607122208735 : Int) * 3423965372814523834688329 * 902712493315933391933875178865886035773023798542557 := rfl
  have hBridge23 : ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH3) = N3.frac (16119095778144741657653729945442032019666263354396956971500579607122208735) (3090856318720818231516849353705367819488916371600100203615940838030537717253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3090856318720818231516849353705367819488916371600100203615940838030537717253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15454281593604091157584246768526839097444581858000501018079704190152688586265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3090856318720818231516849353705367819488916371600100203615940838030537717253 + (16119095778144741657653729945442032019666263354396956971500579607122208735 : Int) * 5) * (15454281593604091157584246768526839097444581858000501018079704190152688586265 : Int) = (3171451797611541939805118003432577979587247688372084988473443736066148760928 : Int) * 5 * 3090856318720818231516849353705367819488916371600100203615940838030537717253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH3)) = N3.frac (3171451797611541939805118003432577979587247688372084988473443736066148760928) (15454281593604091157584246768526839097444581858000501018079704190152688586265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15454281593604091157584246768526839097444581858000501018079704190152688586265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15454281593604091157584246768526839097444581858000501018079704190152688586265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3171451797611541939805118003432577979587247688372084988473443736066148760928 : Int) * 15454281593604091157584246768526839097444581858000501018079704190152688586265 = (3171451797611541939805118003432577979587247688372084988473443736066148760928 : Int) * 15454281593604091157584246768526839097444581858000501018079704190152688586265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH3)) = q11EdgeS001G039082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 2 3 q11EdgeS001G039082P04LogH3 q11EdgeS001G039082P04LogH2 q11EdgeS001G039082P04LogH3_exact hBridge32
theorem q11EdgeS001G039082P04LogH1_exact : hsum (q11EdgeS001G039082P04LogY ^ 2) 1 5 = q11EdgeS001G039082P04LogH1 := by
  have hBridge1 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt2 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge6 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge8 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogH1 = N3.frac (54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929) (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P04LogH2 = N3.frac (3171451797611541939805118003432577979587247688372084988473443736066148760928) (15454281593604091157584246768526839097444581858000501018079704190152688586265) := rfl
  have hInt19 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15454281593604091157584246768526839097444581858000501018079704190152688586265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52914925038225265507075520510943725840577380478298107691165996331988919951893812473776217521905201185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121540960299488282010441 : Int) * (3171451797611541939805118003432577979587247688372084988473443736066148760928 : Int) * (52914925038225265507075520510943725840577380478298107691165996331988919951893812473776217521905201185 : Int) = (385461297025245164789781782192523137962692606813979472684548849257660750408763167695022104908849248 : Int) * 3423965372814523834688329 * 15454281593604091157584246768526839097444581858000501018079704190152688586265 := rfl
  have hBridge23 : ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH2) = N3.frac (385461297025245164789781782192523137962692606813979472684548849257660750408763167695022104908849248) (52914925038225265507075520510943725840577380478298107691165996331988919951893812473776217521905201185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52914925038225265507075520510943725840577380478298107691165996331988919951893812473776217521905201185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52914925038225265507075520510943725840577380478298107691165996331988919951893812473776217521905201185 + (385461297025245164789781782192523137962692606813979472684548849257660750408763167695022104908849248 : Int) * 3) * (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 : Int) = (54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929 : Int) * 3 * 52914925038225265507075520510943725840577380478298107691165996331988919951893812473776217521905201185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH2)) = N3.frac (54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929) (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929 : Int) * 158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 = (54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929 : Int) * 158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH2)) = q11EdgeS001G039082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 1 4 q11EdgeS001G039082P04LogH2 q11EdgeS001G039082P04LogH1 q11EdgeS001G039082P04LogH2_exact hBridge32
theorem q11EdgeS001G039082P04LogH0_exact : hsum (q11EdgeS001G039082P04LogY ^ 2) 0 6 = q11EdgeS001G039082P04LogH0 := by
  have hBridge1 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt2 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge6 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge8 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P04LogH0 = N3.frac (183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428) (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P04LogH1 = N3.frac (54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929) (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555) := rfl
  have hInt19 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121540960299488282010441 : Int) * (54071308929301001001444865857521295254465458298740046109219642879761902203120101976861283836631748929 : Int) * (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) = (2190626270639179735989581723576065196838923809020608257514331090137182064444373046912555541984824188199083885979940689522563 : Int) * 3423965372814523834688329 * 158744775114675796521226561532831177521732141434894323073497988995966759855681437421328652565715603555 := rfl
  have hBridge23 : ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH1) = N3.frac (2190626270639179735989581723576065196838923809020608257514331090137182064444373046912555541984824188199083885979940689522563) (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 + (2190626270639179735989581723576065196838923809020608257514331090137182064444373046912555541984824188199083885979940689522563 : Int) * 1) * (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) = (183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428 : Int) * 1 * 181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH1)) = N3.frac (183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428) (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428 : Int) * 181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 = (183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428 : Int) * 181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P04LogY ^ 2) * q11EdgeS001G039082P04LogH1)) = q11EdgeS001G039082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 0 5 q11EdgeS001G039082P04LogH1 q11EdgeS001G039082P04LogH0 q11EdgeS001G039082P04LogH1_exact hBridge32
theorem q11EdgeS001G039082P04LogP0_exact : (q11EdgeS001G039082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P04LogP0 := by
  have hBridge1 : q11EdgeS001G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P04LogP1_exact : (q11EdgeS001G039082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P04LogP1 := by
  have hBridge1 : q11EdgeS001G039082P04LogP1 = N3.frac (121540960299488282010441) (3423965372814523834688329) := rfl
  have hBridge2 : q11EdgeS001G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt4 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge8 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge10 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121540960299488282010441 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1 * 3423965372814523834688329 := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogP0 * (q11EdgeS001G039082P04LogY ^ 2)) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121540960299488282010441 : Int) * 3423965372814523834688329 = (121540960299488282010441 : Int) * 3423965372814523834688329 := rfl
  have hBridge19 : (q11EdgeS001G039082P04LogP0 * (q11EdgeS001G039082P04LogY ^ 2)) = q11EdgeS001G039082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 0 q11EdgeS001G039082P04LogP0 q11EdgeS001G039082P04LogP1 q11EdgeS001G039082P04LogP0_exact hBridge19
theorem q11EdgeS001G039082P04LogP2_exact : (q11EdgeS001G039082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P04LogP2 := by
  have hBridge1 : q11EdgeS001G039082P04LogP2 = N3.frac (14772205030521786698292689388285438304833014481) (11723538874232901193946430894362156308740568812241) := rfl
  have hBridge2 : q11EdgeS001G039082P04LogP1 = N3.frac (121540960299488282010441) (3423965372814523834688329) := rfl
  have hBridge3 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt4 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge8 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge10 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge9.trans hBridge8
  have hInt11 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11723538874232901193946430894362156308740568812241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121540960299488282010441 : Int) * (121540960299488282010441 : Int) * (11723538874232901193946430894362156308740568812241 : Int) = (14772205030521786698292689388285438304833014481 : Int) * 3423965372814523834688329 * 3423965372814523834688329 := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogP1 * (q11EdgeS001G039082P04LogY ^ 2)) = N3.frac (14772205030521786698292689388285438304833014481) (11723538874232901193946430894362156308740568812241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11723538874232901193946430894362156308740568812241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11723538874232901193946430894362156308740568812241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14772205030521786698292689388285438304833014481 : Int) * 11723538874232901193946430894362156308740568812241 = (14772205030521786698292689388285438304833014481 : Int) * 11723538874232901193946430894362156308740568812241 := rfl
  have hBridge19 : (q11EdgeS001G039082P04LogP1 * (q11EdgeS001G039082P04LogY ^ 2)) = q11EdgeS001G039082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 1 q11EdgeS001G039082P04LogP1 q11EdgeS001G039082P04LogP2 q11EdgeS001G039082P04LogP1_exact hBridge19
theorem q11EdgeS001G039082P04LogP3_exact : (q11EdgeS001G039082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P04LogP3 := by
  have hBridge1 : q11EdgeS001G039082P04LogP3 = N3.frac (1795427985150549562322687883799832778564288033149161825136573146196121) (40140991152218418591127913684485296356998913916884418228778452441955035289) := rfl
  have hBridge2 : q11EdgeS001G039082P04LogP2 = N3.frac (14772205030521786698292689388285438304833014481) (11723538874232901193946430894362156308740568812241) := rfl
  have hBridge3 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt4 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge8 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge10 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge9.trans hBridge8
  have hInt11 : (11723538874232901193946430894362156308740568812241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40140991152218418591127913684485296356998913916884418228778452441955035289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14772205030521786698292689388285438304833014481 : Int) * (121540960299488282010441 : Int) * (40140991152218418591127913684485296356998913916884418228778452441955035289 : Int) = (1795427985150549562322687883799832778564288033149161825136573146196121 : Int) * 11723538874232901193946430894362156308740568812241 * 3423965372814523834688329 := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogP2 * (q11EdgeS001G039082P04LogY ^ 2)) = N3.frac (1795427985150549562322687883799832778564288033149161825136573146196121) (40140991152218418591127913684485296356998913916884418228778452441955035289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40140991152218418591127913684485296356998913916884418228778452441955035289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40140991152218418591127913684485296356998913916884418228778452441955035289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1795427985150549562322687883799832778564288033149161825136573146196121 : Int) * 40140991152218418591127913684485296356998913916884418228778452441955035289 = (1795427985150549562322687883799832778564288033149161825136573146196121 : Int) * 40140991152218418591127913684485296356998913916884418228778452441955035289 := rfl
  have hBridge19 : (q11EdgeS001G039082P04LogP2 * (q11EdgeS001G039082P04LogY ^ 2)) = q11EdgeS001G039082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 2 q11EdgeS001G039082P04LogP2 q11EdgeS001G039082P04LogP3 q11EdgeS001G039082P04LogP2_exact hBridge19
theorem q11EdgeS001G039082P04LogP4_exact : (q11EdgeS001G039082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P04LogP4 := by
  have hBridge1 : q11EdgeS001G039082P04LogP4 = N3.frac (218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361) (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081) := rfl
  have hBridge2 : q11EdgeS001G039082P04LogP3 = N3.frac (1795427985150549562322687883799832778564288033149161825136573146196121) (40140991152218418591127913684485296356998913916884418228778452441955035289) := rfl
  have hBridge3 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt4 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge8 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge10 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge9.trans hBridge8
  have hInt11 : (40140991152218418591127913684485296356998913916884418228778452441955035289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1795427985150549562322687883799832778564288033149161825136573146196121 : Int) * (121540960299488282010441 : Int) * (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 : Int) = (218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361 : Int) * 40140991152218418591127913684485296356998913916884418228778452441955035289 * 3423965372814523834688329 := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogP3 * (q11EdgeS001G039082P04LogY ^ 2)) = N3.frac (218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361) (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361 : Int) * 137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 = (218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361 : Int) * 137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 := rfl
  have hBridge19 : (q11EdgeS001G039082P04LogP3 * (q11EdgeS001G039082P04LogY ^ 2)) = q11EdgeS001G039082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 3 q11EdgeS001G039082P04LogP3 q11EdgeS001G039082P04LogP4 q11EdgeS001G039082P04LogP3_exact hBridge19
theorem q11EdgeS001G039082P04LogP5_exact : (q11EdgeS001G039082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P04LogP5 := by
  have hBridge1 : q11EdgeS001G039082P04LogP5 = N3.frac (26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201) (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649) := rfl
  have hBridge2 : q11EdgeS001G039082P04LogP4 = N3.frac (218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361) (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081) := rfl
  have hBridge3 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt4 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge8 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge10 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge9.trans hBridge8
  have hInt11 : (137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218218041463773181078484978546230735667809724199720055064442487403144000154022073573555699361 : Int) * (121540960299488282010441 : Int) * (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 : Int) = (26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201 : Int) * 137441363735650040278118235093360326858642546696878201795236354109062129745178733698120045511442081 * 3423965372814523834688329 := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogP4 * (q11EdgeS001G039082P04LogY ^ 2)) = N3.frac (26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201) (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201 : Int) * 470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 = (26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201 : Int) * 470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 := rfl
  have hBridge19 : (q11EdgeS001G039082P04LogP4 * (q11EdgeS001G039082P04LogY ^ 2)) = q11EdgeS001G039082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 4 q11EdgeS001G039082P04LogP4 q11EdgeS001G039082P04LogP5 q11EdgeS001G039082P04LogP4_exact hBridge19
theorem q11EdgeS001G039082P04LogP6_exact : (q11EdgeS001G039082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P04LogP6 := by
  have hBridge1 : q11EdgeS001G039082P04LogP6 = N3.frac (3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641) (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521) := rfl
  have hBridge2 : q11EdgeS001G039082P04LogP5 = N3.frac (26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201) (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649) := rfl
  have hBridge3 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hInt4 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge8 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge10 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge9.trans hBridge8
  have hInt11 : (470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26522430314180543992201509447881917165829797238318859338360787286330585732062072699032623024037268063115882859028201 : Int) * (121540960299488282010441 : Int) * (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 : Int) = (3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641 : Int) * 470594470223271566457437196029804494010747666835976267045865345307555717492671352584957589222668585777546699491903970172649 * 3423965372814523834688329 := rfl
  have hBridge15 : (q11EdgeS001G039082P04LogP5 * (q11EdgeS001G039082P04LogY ^ 2)) = N3.frac (3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641) (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641 : Int) * 1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 = (3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641 : Int) * 1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 := rfl
  have hBridge19 : (q11EdgeS001G039082P04LogP5 * (q11EdgeS001G039082P04LogY ^ 2)) = q11EdgeS001G039082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04LogY ^ 2) 5 q11EdgeS001G039082P04LogP5 q11EdgeS001G039082P04LogP6 q11EdgeS001G039082P04LogP5_exact hBridge19
def q11EdgeS001G039082P04LogPositive : QI := ⟨((1104926343797 : Rat) / 1099511627776), ((552463172759 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082P04LogPositive_exact : logPos q11EdgeS001G039082P04LogArgument q11EdgeS001G039082P04LogK = q11EdgeS001G039082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P04LogArgument q11EdgeS001G039082P04LogK q11EdgeS001G039082P04LogDown q11EdgeS001G039082P04LogUp q11EdgeS001G039082P04LogY q11EdgeS001G039082P04LogH0 q11EdgeS001G039082P04LogP6 q11EdgeS001G039082P04LogPositive
    q11EdgeS001G039082P04LogDown_exact q11EdgeS001G039082P04LogUp_exact q11EdgeS001G039082P04LogY_exact q11EdgeS001G039082P04LogH0_exact q11EdgeS001G039082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P04LogDown = N3.frac (750884376547) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P04LogUp = N3.frac (187721094137) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G039082P04LogY = N3.frac (-348627251229) (1850396004323) := rfl
  have hBridge7 : q11EdgeS001G039082P04LogH0 = N3.frac (183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428) (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865) := rfl
  have hBridge8 : q11EdgeS001G039082P04LogP6 = N3.frac (3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641) (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750884376547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750884376546 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850396004323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850396004322 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348627251229 : Int) * 1 < (0 : Int) * 1850396004323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348627251228 rfl
  have hBridge16 : q11EdgeS001G039082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082P04LogY) = N3.frac (348627251229) (1850396004323) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348627251229) (1850396004323))
  have hInt18 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348627251229 : Int) * (183369497306598732822102902195050795390976775540871471070172489033546133299122843792121227392712229712554563190362969205992428 : Int) * (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 : Int) = (-63927603805243035267064316647643989205186335606191740702379829822662335222434822268048770193062923151699518156737026617075912848627694012 : Int) * 1850396004323 * 181178871035959553086113320471474730194137851731850862812658157943408951234678470745208671850727405524355479304383028516469865 := rfl
  have hBridge22 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0) = N3.frac (-63927603805243035267064316647643989205186335606191740702379829822662335222434822268048770193062923151699518156737026617075912848627694012) (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63927603805243035267064316647643989205186335606191740702379829822662335222434822268048770193062923151699518156737026617075912848627694012 : Int) * (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 : Int) = (-127855207610486070534128633295287978410372671212383481404759659645324670444869644536097540386125846303399036313474053234151825697255388024 : Int) * 1 * 335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) = N3.frac (-127855207610486070534128633295287978410372671212383481404759659645324670444869644536097540386125846303399036313474053234151825697255388024) (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2981541547199819700354630543387531944656923400101236197149386627570426344246174163047691498603012508552904343944131896311390752872017796560524339279244576351283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348627251229 : Int) * (3223561649861762019669976024704848701150932623956633126530223577547030358139541280435776189280436068641610727123848656823557039971795446641 : Int) * (2981541547199819700354630543387531944656923400101236197149386627570426344246174163047691498603012508552904343944131896311390752872017796560524339279244576351283 : Int) = (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789 : Int) * 1850396004323 * 1611299170682477364571843484499238304215268629514239066534585647040640269482579014478253530062496080889027962804104641984335453369838473301235313521 := rfl
  have hBridge32 : ((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) = N3.frac (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789) (2981541547199819700354630543387531944656923400101236197149386627570426344246174163047691498603012508552904343944131896311390752872017796560524339279244576351283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850396004323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348627251229 : Int) * (-348627251229 : Int) * (3423965372814523834688329 : Int) = (121540960299488282010441 : Int) * 1850396004323 * 1850396004323 := rfl
  have hBridge37 : (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) = N3.frac (121540960299488282010441) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082P04LogY ^ 2) = (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogY) := pow_two q11EdgeS001G039082P04LogY
  have hBridge39 : (q11EdgeS001G039082P04LogY ^ 2) = N3.frac (121540960299488282010441) (3423965372814523834688329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3423965372814523834688329 - (121540960299488282010441 : Int) * 1) * (3423965372814523834688329 : Int) = (3302424412515035552677888 : Int) * 1 * 3423965372814523834688329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2)) = N3.frac (3302424412515035552677888) (3423965372814523834688329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2981541547199819700354630543387531944656923400101236197149386627570426344246174163047691498603012508552904343944131896311390752872017796560524339279244576351283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3423965372814523834688329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2875705365065299544056549106516839774937491087206256004624573769785790238097902756794830226223976757966576708515860682483896788702131810862364661851697526603776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3302424412515035552677888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789 : Int) * 3423965372814523834688329 * (2875705365065299544056549106516839774937491087206256004624573769785790238097902756794830226223976757966576708515860682483896788702131810862364661851697526603776 : Int) = (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789 : Int) * 2981541547199819700354630543387531944656923400101236197149386627570426344246174163047691498603012508552904343944131896311390752872017796560524339279244576351283 * (3302424412515035552677888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))) = N3.frac (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789) (2875705365065299544056549106516839774937491087206256004624573769785790238097902756794830226223976757966576708515860682483896788702131810862364661851697526603776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2875705365065299544056549106516839774937491087206256004624573769785790238097902756794830226223976757966576708515860682483896788702131810862364661851697526603776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789 : Int) * (1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 : Int) = (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789 : Int) * 1 * 2875705365065299544056549106516839774937491087206256004624573769785790238097902756794830226223976757966576708515860682483896788702131810862364661851697526603776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2)))) = N3.frac (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789) (1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G039082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G039082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G039082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((187721094137 : Int) * 1099511627776 - (750884376547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G039082P04LogUp - q11EdgeS001G039082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750884376547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750884376547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750884376547 : Int) = (1 : Int) * 1099511627776 * (750884376547 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082P04LogUp - q11EdgeS001G039082P04LogDown) / q11EdgeS001G039082P04LogDown) = N3.frac (1) (750884376547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127855207610486070534128633295287978410372671212383481404759659645324670444869644536097540386125846303399036313474053234151825697255388024 : Int) * 1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 - (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789 : Int) * 335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395) * (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) = (-211116079872694935322169144212090681596289478181699200820246557551143756848077693895157578522381617519057256158491664901341160493014256044156843787457460763545421 : Int) * 335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 * 1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) = N3.frac (-211116079872694935322169144212090681596289478181699200820246557551143756848077693895157578522381617519057256158491664901341160493014256044156843787457460763545421) (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-211116079872694935322169144212090681596289478181699200820246557551143756848077693895157578522381617519057256158491664901341160493014256044156843787457460763545421 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880) * (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 : Int) = (53052848864079618968938343093508388580855380658384071166954001764865057031873109987743418660184273825347391678231645199680740408047063069952405622474546652388894833490572211267 : Int) * 553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) + ((q11EdgeS001G039082P04LogK : Rat) * L2.lo)) = N3.frac (53052848864079618968938343093508388580855380658384071166954001764865057031873109987743418660184273825347391678231645199680740408047063069952405622474546652388894833490572211267) (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127855207610486070534128633295287978410372671212383481404759659645324670444869644536097540386125846303399036313474053234151825697255388024 : Int) * 1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 + (1123821437158526240752095171233183998710580529339781321003836000231027716230003703013299688139886842036991911728227350279800425299658726250310171171789 : Int) * 335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395) * (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) = (-211116079007352428710103938832977399746737799174552193228614940378190036670186352398054727202140857651344387790007892870606100777567928563419624574718628961267891 : Int) * 335252659032691672680784891738402839250497162922467842181882684764973366518200999740566174589435676683339855564701875467609604593239226395 * 1437852682532649772028274553258419887468745543603128002312286884892895119048951378397415113111988378983288354257930341241948394351065905431182330925848763301888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) = N3.frac (-211116079007352428710103938832977399746737799174552193228614940378190036670186352398054727202140857651344387790007892870606100777567928563419624574718628961267891) (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750884376547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-211116079007352428710103938832977399746737799174552193228614940378190036670186352398054727202140857651344387790007892870606100777567928563419624574718628961267891 : Int) * 750884376547 + (1 : Int) * 553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880) * (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) = (-211116079006615200316405404571721459774832600694242724829770635397309204457821942513635299524629056714699036131281198763621776596000825608399616198362346092572851 : Int) * 553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 * 750884376547 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) + ((q11EdgeS001G039082P04LogUp - q11EdgeS001G039082P04LogDown) / q11EdgeS001G039082P04LogDown)) = N3.frac (-211116079006615200316405404571721459774832600694242724829770635397309204457821942513635299524629056714699036131281198763621776596000825608399616198362346092572851) (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-211116079006615200316405404571721459774832600694242724829770635397309204457821942513635299524629056714699036131281198763621776596000825608399616198362346092572851 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880) * (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 : Int) = (53052848946675418892536717098436916617537380713073999155371327378116644036728858382031463421786699721584214728187651935438235900008736501207128966585553905859752491382122613693 : Int) * 553573282775070162230885703004491656675467034287204280890230450683764620833846280683004818548115525908566016389303181378150131825160373591005197406451773871226880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) + ((q11EdgeS001G039082P04LogUp - q11EdgeS001G039082P04LogDown) / q11EdgeS001G039082P04LogDown)) + ((q11EdgeS001G039082P04LogK : Rat) * L2.hi)) = N3.frac (53052848946675418892536717098436916617537380713073999155371327378116644036728858382031463421786699721584214728187651935438235900008736501207128966585553905859752491382122613693) (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104926343797 : Int) * 52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 ≤ (53052848864079618968938343093508388580855380658384071166954001764865057031873109987743418660184273825347391678231645199680740408047063069952405622474546652388894833490572211267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17375516295487899964215305424446180196138739421856528019854446193281533914892204445399071741083916271338343966257463376583991002229849557691383247826362220895531959850937352192 rfl
  have hInt115 : (53052848864079618968938343093508388580855380658384071166954001764865057031873109987743418660184273825347391678231645199680740408047063069952405622474546652388894833490572211267 : Int) * 1099511627776 < ((1104926343797 : Int)+1) * 52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35417345907639976530276815604882324049187019921024129261089467331705173852007503413926796727020973208162046695869381160974577172624464635176391468212510867104468040149062647807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) + ((q11EdgeS001G039082P04LogK : Rat) * L2.lo))) = N3.frac (1104926343797) 1099511627776 := root129_rdn_cert (1104926343797 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104926345518 : Int)-1) * 52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 < (53052848946675418892536717098436916617537380713073999155371327378116644036728858382031463421786699721584214728187651935438235900008736501207128966585553905859752491382122613693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28694948372004966863577243131298196447276415164080963823193047140376507921741042850738465922438995978672336329629031535608208056621535997158640563650380068029047007610056736767 rfl
  have hInt119 : (53052848946675418892536717098436916617537380713073999155371327378116644036728858382031463421786699721584214728187651935438235900008736501207128966585553905859752491382122613693 : Int) * 1099511627776 ≤ (1104926345518 : Int) * 52792862203127876494492121029328504245325759342880657280943913524986707766899707859325868468104889479500390662126844537558568174854314192867774716038873088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24097913831122909630914877898030307798049344178799693457750866384610199845158665008587402545665893500828054332497813001950360118232778195709134152388493019970952992389943263232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) + ((q11EdgeS001G039082P04LogUp - q11EdgeS001G039082P04LogDown) / q11EdgeS001G039082P04LogDown)) + ((q11EdgeS001G039082P04LogK : Rat) * L2.hi))) = N3.frac (1104926345518) 1099511627776 := root129_rup_cert (1104926345518 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082P04LogPositive.lo = N3.frac (1104926343797) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082P04LogPositive.hi = N3.frac (552463172759) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104926343797 : Int) * 1099511627776 = (1104926343797 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) + ((q11EdgeS001G039082P04LogK : Rat) * L2.lo))) = q11EdgeS001G039082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104926345518 : Int) * 549755813888 = (552463172759 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082P04LogY * q11EdgeS001G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P04LogY) * q11EdgeS001G039082P04LogP6) / ((1 : Rat) - (q11EdgeS001G039082P04LogY ^ 2))))) + ((q11EdgeS001G039082P04LogUp - q11EdgeS001G039082P04LogDown) / q11EdgeS001G039082P04LogDown)) + ((q11EdgeS001G039082P04LogK : Rat) * L2.hi))) = q11EdgeS001G039082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082P04LogValue : QI := ⟨((1104926343797 : Rat) / 1099511627776), ((552463172759 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082P04LogValue_exact : logI q11EdgeS001G039082P04LogArgument = q11EdgeS001G039082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P04LogArgument q11EdgeS001G039082P04LogK q11EdgeS001G039082P04LogPositive q11EdgeS001G039082P04LogValue q11EdgeS001G039082P04LogK_exact q11EdgeS001G039082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P04LogArgument = N3.frac (68802575201124451621112756994907685342439721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (68802575201124451621112756994907685342439721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68802575201124451621112756994907685342439720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P04LogPositive.lo = N3.frac (1104926343797) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082P04LogPositive.hi = N3.frac (552463172759) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G039082P04LogValue.lo = N3.frac (1104926343797) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082P04LogValue.hi = N3.frac (552463172759) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1104926343797 : Int) * 1099511627776 = (1104926343797 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082P04LogPositive.lo = q11EdgeS001G039082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (552463172759 : Int) * 549755813888 = (552463172759 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G039082P04LogPositive.hi = q11EdgeS001G039082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P04AtanMagnitude : Rat := ((201590817848673830779 : Rat) / 17049725550000000000)
def q11EdgeS001G039082P04AtanReduced : Rat := ((17049725550000000000 : Rat) / 201590817848673830779)
def q11EdgeS001G039082P04AtanRatio : Rat := ((17049725550000000000 : Rat) / 201590817848673830779)
def q11EdgeS001G039082P04AtanDown : Rat := ((46496094645 : Rat) / 549755813888)
def q11EdgeS001G039082P04AtanUp : Rat := ((92992189291 : Rat) / 1099511627776)
def q11EdgeS001G039082P04AtanIndex : Nat := 0
theorem q11EdgeS001G039082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P04AtanArgument = q11EdgeS001G039082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P04AtanArgument = N3.frac (201590817848673830779) (17049725550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17049725550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17049725549999999999 rfl
  have hInt5 : (0 : Int) * 17049725550000000000 ≤ (201590817848673830779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201590817848673830779 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P04AtanMagnitude = N3.frac (201590817848673830779) (17049725550000000000) := rfl
  have hInt8 : (17049725550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17049725550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201590817848673830779 : Int) * 17049725550000000000 = (201590817848673830779 : Int) * 17049725550000000000 := rfl
  have hBridge11 : q11EdgeS001G039082P04AtanArgument = q11EdgeS001G039082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P04AtanMagnitude = q11EdgeS001G039082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P04AtanMagnitude = N3.frac (201590817848673830779) (17049725550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17049725550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17049725549999999999 rfl
  have hInt5 : (1 : Int) * 17049725550000000000 < (201590817848673830779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184541092298673830778 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17049725550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17049725550000000000 * (201590817848673830779 : Int) = (17049725550000000000 : Int) * 1 * (201590817848673830779 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P04AtanMagnitude) = N3.frac (17049725550000000000) (201590817848673830779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P04AtanReduced = N3.frac (17049725550000000000) (201590817848673830779) := rfl
  have hInt14 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17049725550000000000 : Int) * 201590817848673830779 = (17049725550000000000 : Int) * 201590817848673830779 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P04AtanMagnitude) = q11EdgeS001G039082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P04AtanIndex_exact : atIdx q11EdgeS001G039082P04AtanReduced = q11EdgeS001G039082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P04AtanReduced = N3.frac (17049725550000000000) (201590817848673830779) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (201590817848673830779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201590817848673830778 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17049725550000000000 : Int) * 8 < (1 : Int) * 201590817848673830779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65193013448673830778 rfl
  have hBridge13 : q11EdgeS001G039082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P04AtanIndex]
theorem q11EdgeS001G039082P04AtanRatio_exact : (q11EdgeS001G039082P04AtanReduced - (q11EdgeS001G039082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P04AtanReduced * ((q11EdgeS001G039082P04AtanIndex : Rat) / 4)) = q11EdgeS001G039082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P04AtanReduced = N3.frac (17049725550000000000) (201590817848673830779) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17049725550000000000 : Int) * 1 - (0 : Int) * 201590817848673830779) * (201590817848673830779 : Int) = (17049725550000000000 : Int) * 201590817848673830779 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P04AtanReduced - ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (17049725550000000000) (201590817848673830779) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17049725550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 201590817848673830779 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P04AtanReduced * ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P04AtanReduced * ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17049725550000000000 : Int) * 1 * (201590817848673830779 : Int) = (17049725550000000000 : Int) * 201590817848673830779 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P04AtanReduced - ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P04AtanReduced * ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17049725550000000000) (201590817848673830779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P04AtanRatio = N3.frac (17049725550000000000) (201590817848673830779) := rfl
  have hInt35 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (201590817848673830779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17049725550000000000 : Int) * 201590817848673830779 = (17049725550000000000 : Int) * 201590817848673830779 := rfl
  have hBridge38 : ((q11EdgeS001G039082P04AtanReduced - ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P04AtanReduced * ((q11EdgeS001G039082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P04AtanDown_exact : rdn q11EdgeS001G039082P04AtanRatio = q11EdgeS001G039082P04AtanDown := by
  have hBridge1 : q11EdgeS001G039082P04AtanRatio = N3.frac (17049725550000000000) (201590817848673830779) := rfl
  have hInt2 : 0 < (201590817848673830779 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92992189290 : Int) * 201590817848673830779 ≤ (17049725550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104769429529803843090 rfl
  have hInt4 : (17049725550000000000 : Int) * 1099511627776 < ((92992189290 : Int)+1) * 201590817848673830779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96821388318869987688 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P04AtanRatio) = N3.frac (92992189290) 1099511627776 := root129_rdn_cert (92992189290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92992189290 : Int) * 549755813888 = (46496094645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P04AtanRatio) = q11EdgeS001G039082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P04AtanUp_exact : rup q11EdgeS001G039082P04AtanRatio = q11EdgeS001G039082P04AtanUp := by
  have hBridge1 : q11EdgeS001G039082P04AtanRatio = N3.frac (17049725550000000000) (201590817848673830779) := rfl
  have hInt2 : 0 < (201590817848673830779 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92992189291 : Int)-1) * 201590817848673830779 < (17049725550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104769429529803843089 rfl
  have hInt4 : (17049725550000000000 : Int) * 1099511627776 ≤ (92992189291 : Int) * 201590817848673830779 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96821388318869987689 rfl
  have hBridge5 : (rup q11EdgeS001G039082P04AtanRatio) = N3.frac (92992189291) 1099511627776 := root129_rup_cert (92992189291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P04AtanUp = N3.frac (92992189291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92992189291 : Int) * 1099511627776 = (92992189291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P04AtanRatio) = q11EdgeS001G039082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P04AtanH0 : Rat := ((2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G039082P04AtanH1 : Rat := ((8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561 : Rat) / (3 * 2 ^ 312))
def q11EdgeS001G039082P04AtanH2 : Rat := ((27466711925951033528048019804570500525765690089013622750456226769666809 : Rat) / (5 * 2 ^ 234))
def q11EdgeS001G039082P04AtanH3 : Rat := ((90838634164352690487774604597480482999562812261 : Rat) / (7 * 2 ^ 156))
def q11EdgeS001G039082P04AtanH4 : Rat := ((300462638416827186487069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G039082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P04AtanP1 : Rat := ((2161886817236797676025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G039082P04AtanP2 : Rat := ((4673754610542251037245442064220840859800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G039082P04AtanP3 : Rat := ((10104128479530995969013031202668169629789190353832775844842515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G039082P04AtanP4 : Rat := ((21843982159564948670500369285673899849893654462629208407935020742337479307114750390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G039082P04AtanP5 : Rat := ((47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G039082P04AtanP6 : Rat := ((102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G039082P04AtanH6_exact : hsum (-q11EdgeS001G039082P04AtanDown ^ 2) 6 0 = q11EdgeS001G039082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge8 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (-2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P04AtanH5_exact : hsum (-q11EdgeS001G039082P04AtanDown ^ 2) 5 1 = q11EdgeS001G039082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge8 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (-2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2161886817236797676025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH6)) = q11EdgeS001G039082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P04AtanDown ^ 2) 5 0 q11EdgeS001G039082P04AtanH6 q11EdgeS001G039082P04AtanH5 q11EdgeS001G039082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e2675ccaee9cc95 : q11EdgeS001G039082P04AtanH4 = N3.frac (300462638416827186487069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanH4_exact : hsum (-q11EdgeS001G039082P04AtanDown ^ 2) 4 2 = q11EdgeS001G039082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge8 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (-2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P04AtanH4 = N3.frac (300462638416827186487069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e2675ccaee9cc95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2161886817236797676025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-196535165203345243275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH5) = N3.frac (-196535165203345243275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-196535165203345243275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300462638416827186487069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH5)) = N3.frac (300462638416827186487069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300462638416827186487069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300462638416827186487069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH5)) = q11EdgeS001G039082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P04AtanDown ^ 2) 4 1 q11EdgeS001G039082P04AtanH5 q11EdgeS001G039082P04AtanH4 q11EdgeS001G039082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee972ef1d203eb0e : q11EdgeS001G039082P04AtanH3 = N3.frac (90838634164352690487774604597480482999562812261) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanH3_exact : hsum (-q11EdgeS001G039082P04AtanDown ^ 2) 3 3 = q11EdgeS001G039082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge8 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (-2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P04AtanH3 = N3.frac (90838634164352690487774604597480482999562812261) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee972ef1d203eb0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P04AtanH4 = N3.frac (300462638416827186487069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e2675ccaee9cc95
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2161886817236797676025 : Int) * (300462638416827186487069 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-72174024118391699993671063898172246990424525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH4) = N3.frac (-72174024118391699993671063898172246990424525) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-72174024118391699993671063898172246990424525 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90838634164352690487774604597480482999562812261 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH4)) = N3.frac (90838634164352690487774604597480482999562812261) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90838634164352690487774604597480482999562812261 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90838634164352690487774604597480482999562812261 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH4)) = q11EdgeS001G039082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P04AtanDown ^ 2) 3 2 q11EdgeS001G039082P04AtanH4 q11EdgeS001G039082P04AtanH3 q11EdgeS001G039082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_397e5ec72126b296 : q11EdgeS001G039082P04AtanH2 = N3.frac (27466711925951033528048019804570500525765690089013622750456226769666809) (((5 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanH2_exact : hsum (-q11EdgeS001G039082P04AtanDown ^ 2) 2 4 = q11EdgeS001G039082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge8 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (-2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P04AtanH2 = N3.frac (27466711925951033528048019804570500525765690089013622750456226769666809) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_397e5ec72126b296
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P04AtanH3 = N3.frac (90838634164352690487774604597480482999562812261) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee972ef1d203eb0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2161886817236797676025 : Int) * (90838634164352690487774604597480482999562812261 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (-28054692242244324338200728907520256807749159933584694038774025106075 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH3) = N3.frac (-28054692242244324338200728907520256807749159933584694038774025106075) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 234 : Nat) : Int) + (-28054692242244324338200728907520256807749159933584694038774025106075 : Int) * 5) * (((5 * 2 ^ 234 : Nat) : Int) : Int) = (27466711925951033528048019804570500525765690089013622750456226769666809 : Int) * 5 * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH3)) = N3.frac (27466711925951033528048019804570500525765690089013622750456226769666809) (((5 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (27466711925951033528048019804570500525765690089013622750456226769666809 : Int) * ((5 * 2 ^ 234 : Nat) : Int) = (27466711925951033528048019804570500525765690089013622750456226769666809 : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH3)) = q11EdgeS001G039082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P04AtanDown ^ 2) 2 3 q11EdgeS001G039082P04AtanH3 q11EdgeS001G039082P04AtanH2 q11EdgeS001G039082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_854ca2e08742936c : q11EdgeS001G039082P04AtanH1 = N3.frac (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561) (((3 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanH1_exact : hsum (-q11EdgeS001G039082P04AtanDown ^ 2) 1 5 = q11EdgeS001G039082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge8 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (-2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P04AtanH1 = N3.frac (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561) (((3 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_854ca2e08742936c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P04AtanH2 = N3.frac (27466711925951033528048019804570500525765690089013622750456226769666809) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_397e5ec72126b296
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2161886817236797676025 : Int) * (27466711925951033528048019804570500525765690089013622750456226769666809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (-11875984485110854624785074077168901835613976686423692720876279728155854573420889266955510845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH2) = N3.frac (-11875984485110854624785074077168901835613976686423692720876279728155854573420889266955510845) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 312 : Nat) : Int) + (-11875984485110854624785074077168901835613976686423692720876279728155854573420889266955510845 : Int) * 3) * (((3 * 2 ^ 312 : Nat) : Int) : Int) = (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561 : Int) * 3 * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH2)) = N3.frac (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561) (((3 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt31 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt32 : (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561 : Int) * ((3 * 2 ^ 312 : Nat) : Int) = (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561 : Int) * ((3 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH2)) = q11EdgeS001G039082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P04AtanDown ^ 2) 1 4 q11EdgeS001G039082P04AtanH2 q11EdgeS001G039082P04AtanH1 q11EdgeS001G039082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7eb2083d227cc25c : q11EdgeS001G039082P04AtanH0 = N3.frac (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanH0_exact : hsum (-q11EdgeS001G039082P04AtanDown ^ 2) 0 6 = q11EdgeS001G039082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge8 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (-2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P04AtanH0 = N3.frac (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7eb2083d227cc25c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P04AtanH1 = N3.frac (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561) (((3 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_854ca2e08742936c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt22 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2161886817236797676025 : Int) * (8308071405610722445481198317493306242159972610396403804443002441371078240110364480726329119561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (-5987036682817270896610059361620870591694669804378056639817831393602840333353410079284627585644614455626109722741675 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH1) = N3.frac (-5987036682817270896610059361620870591694669804378056639817831393602840333353410079284627585644614455626109722741675) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 390 : Nat) : Int) + (-5987036682817270896610059361620870591694669804378056639817831393602840333353410079284627585644614455626109722741675 : Int) * 1) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549 : Int) * 1 * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH1)) = N3.frac (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P04AtanDown ^ 2)) * q11EdgeS001G039082P04AtanH1)) = q11EdgeS001G039082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P04AtanDown ^ 2) 0 5 q11EdgeS001G039082P04AtanH1 q11EdgeS001G039082P04AtanH0 q11EdgeS001G039082P04AtanH1_exact hBridge33
theorem q11EdgeS001G039082P04AtanP0_exact : (q11EdgeS001G039082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a555ff91d7f436b9 : q11EdgeS001G039082P04AtanP1 = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanP1_exact : (q11EdgeS001G039082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P04AtanP1 = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a555ff91d7f436b9
  have hBridge2 : q11EdgeS001G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge10 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2161886817236797676025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04AtanP0 * (q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2161886817236797676025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2161886817236797676025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P04AtanP0 * (q11EdgeS001G039082P04AtanDown ^ 2)) = q11EdgeS001G039082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04AtanDown ^ 2) 0 q11EdgeS001G039082P04AtanP0 q11EdgeS001G039082P04AtanP1 q11EdgeS001G039082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_556922ad2486acbb : q11EdgeS001G039082P04AtanP2 = N3.frac (4673754610542251037245442064220840859800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanP2_exact : (q11EdgeS001G039082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P04AtanP2 = N3.frac (4673754610542251037245442064220840859800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_556922ad2486acbb
  have hBridge2 : q11EdgeS001G039082P04AtanP1 = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a555ff91d7f436b9
  have hBridge3 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge10 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2161886817236797676025 : Int) * (2161886817236797676025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4673754610542251037245442064220840859800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04AtanP1 * (q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (4673754610542251037245442064220840859800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4673754610542251037245442064220840859800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4673754610542251037245442064220840859800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P04AtanP1 * (q11EdgeS001G039082P04AtanDown ^ 2)) = q11EdgeS001G039082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04AtanDown ^ 2) 1 q11EdgeS001G039082P04AtanP1 q11EdgeS001G039082P04AtanP2 q11EdgeS001G039082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8fbae0741b95e3a : q11EdgeS001G039082P04AtanP3 = N3.frac (10104128479530995969013031202668169629789190353832775844842515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanP3_exact : (q11EdgeS001G039082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P04AtanP3 = N3.frac (10104128479530995969013031202668169629789190353832775844842515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8fbae0741b95e3a
  have hBridge2 : q11EdgeS001G039082P04AtanP2 = N3.frac (4673754610542251037245442064220840859800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_556922ad2486acbb
  have hBridge3 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge10 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4673754610542251037245442064220840859800625 : Int) * (2161886817236797676025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10104128479530995969013031202668169629789190353832775844842515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04AtanP2 * (q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (10104128479530995969013031202668169629789190353832775844842515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10104128479530995969013031202668169629789190353832775844842515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10104128479530995969013031202668169629789190353832775844842515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P04AtanP2 * (q11EdgeS001G039082P04AtanDown ^ 2)) = q11EdgeS001G039082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04AtanDown ^ 2) 2 q11EdgeS001G039082P04AtanP2 q11EdgeS001G039082P04AtanP3 q11EdgeS001G039082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c78cc7d59f5cf821 : q11EdgeS001G039082P04AtanP4 = N3.frac (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanP4_exact : (q11EdgeS001G039082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P04AtanP4 = N3.frac (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c78cc7d59f5cf821
  have hBridge2 : q11EdgeS001G039082P04AtanP3 = N3.frac (10104128479530995969013031202668169629789190353832775844842515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8fbae0741b95e3a
  have hBridge3 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge10 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10104128479530995969013031202668169629789190353832775844842515625 : Int) * (2161886817236797676025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04AtanP3 * (q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P04AtanP3 * (q11EdgeS001G039082P04AtanDown ^ 2)) = q11EdgeS001G039082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04AtanDown ^ 2) 3 q11EdgeS001G039082P04AtanP3 q11EdgeS001G039082P04AtanP4 q11EdgeS001G039082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4029dab2319f26d3 : q11EdgeS001G039082P04AtanP5 = N3.frac (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanP5_exact : (q11EdgeS001G039082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P04AtanP5 = N3.frac (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4029dab2319f26d3
  have hBridge2 : q11EdgeS001G039082P04AtanP4 = N3.frac (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c78cc7d59f5cf821
  have hBridge3 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge10 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21843982159564948670500369285673899849893654462629208407935020742337479307114750390625 : Int) * (2161886817236797676025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04AtanP4 * (q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P04AtanP4 * (q11EdgeS001G039082P04AtanDown ^ 2)) = q11EdgeS001G039082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04AtanDown ^ 2) 4 q11EdgeS001G039082P04AtanP4 q11EdgeS001G039082P04AtanP5 q11EdgeS001G039082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c3b15c812ea7b95f : q11EdgeS001G039082P04AtanP6 = N3.frac (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanP6_exact : (q11EdgeS001G039082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P04AtanP6 = N3.frac (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3b15c812ea7b95f
  have hBridge2 : q11EdgeS001G039082P04AtanP5 = N3.frac (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4029dab2319f26d3
  have hBridge3 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46496094645 : Int) * (46496094645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2161886817236797676025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P04AtanDown ^ 2) = (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanDown) := pow_two q11EdgeS001G039082P04AtanDown
  have hBridge10 : (q11EdgeS001G039082P04AtanDown ^ 2) = N3.frac (2161886817236797676025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47224217066719257196552965722553011967215239245164718536405246297765353360057358601919088031122960947265625 : Int) * (2161886817236797676025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P04AtanP5 * (q11EdgeS001G039082P04AtanDown ^ 2)) = N3.frac (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P04AtanP5 * (q11EdgeS001G039082P04AtanDown ^ 2)) = q11EdgeS001G039082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P04AtanDown ^ 2) 5 q11EdgeS001G039082P04AtanP5 q11EdgeS001G039082P04AtanP6 q11EdgeS001G039082P04AtanP5_exact hBridge19
def q11EdgeS001G039082P04AtanSeries : QI := ⟨((35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Rat) / (1 * 2 ^ 507)), ((35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Rat) / (1 * 2 ^ 507))⟩
def q11EdgeS001G039082P04AtanShifted : QI := ⟨((35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Rat) / (1 * 2 ^ 507)), ((35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Rat) / (1 * 2 ^ 507))⟩
def q11EdgeS001G039082P04AtanPositive : QI := ⟨((59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719 : Rat) / (95367431640625 * 2 ^ 507)), ((59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233 : Rat) / (95367431640625 * 2 ^ 507))⟩
def q11EdgeS001G039082P04AtanValue : QI := ⟨((1634337417067 : Rat) / 1099511627776), ((1634337417069 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_498d63829dc4d9aa : q11EdgeS001G039082P04AtanSeries.lo = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5be4fecabed1893 : q11EdgeS001G039082P04AtanSeries.hi = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanSeries_exact : atser q11EdgeS001G039082P04AtanRatio = q11EdgeS001G039082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P04AtanRatio q11EdgeS001G039082P04AtanDown q11EdgeS001G039082P04AtanUp q11EdgeS001G039082P04AtanH0 q11EdgeS001G039082P04AtanP6 q11EdgeS001G039082P04AtanSeries
    q11EdgeS001G039082P04AtanDown_exact q11EdgeS001G039082P04AtanUp_exact q11EdgeS001G039082P04AtanH0_exact q11EdgeS001G039082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P04AtanDown = N3.frac (46496094645) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G039082P04AtanUp = N3.frac (92992189291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082P04AtanH0 = N3.frac (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7eb2083d227cc25c
  have hBridge7 : q11EdgeS001G039082P04AtanP6 = N3.frac (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3b15c812ea7b95f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (46496094645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46496094645 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt15 : (46496094645 : Int) * (2515741359886429398689248507047570412933408643505410530108872946478123353042468069051228412726989986555998081656894549 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (116972148371620427772565737527608783437053500370888632577521778673726842845047344042996311631667248960874964397157407367088590105 : Int) * 549755813888 * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanH0) = N3.frac (116972148371620427772565737527608783437053500370888632577521778673726842845047344042996311631667248960874964397157407367088590105) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46496094645 : Int) * (102093412330869356426759496913098235079487900089323218141589417108520975669383228751754934892781698128756696908094957578369140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4746944962367111651548848579124000878438328500685476304707322548608173520691384832817282662620590763518490775616362014211111567247314453125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanP6) = N3.frac (4746944962367111651548848579124000878438328500685476304707322548608173520691384832817282662620590763518490775616362014211111567247314453125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4746944962367111651548848579124000878438328500685476304707322548608173520691384832817282662620590763518490775616362014211111567247314453125 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (365149612489777819349911429163384682956794500052728946515947888354474886207029602524406358663122366424499290432027847247008582095947265625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanP6) / (13 : Rat)) = N3.frac (365149612489777819349911429163384682956794500052728946515947888354474886207029602524406358663122366424499290432027847247008582095947265625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : ((116972148371620427772565737527608783437053500370888632577521778673726842845047344042996311631667248960874964397157407367088590105 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (365149612489777819349911429163384682956794500052728946515947888354474886207029602524406358663122366424499290432027847247008582095947265625 : Int) * ((1 * 2 ^ 429 : Nat) : Int)) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanH0) - ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanP6) / (13 : Rat))) = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : ((116972148371620427772565737527608783437053500370888632577521778673726842845047344042996311631667248960874964397157407367088590105 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (365149612489777819349911429163384682956794500052728946515947888354474886207029602524406358663122366424499290432027847247008582095947265625 : Int) * ((1 * 2 ^ 429 : Nat) : Int)) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35352662585561674404446692873759262398491140611195726313445868688570593463148533221668975351171862410265628653593561714308759911443403313812564816262745 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanH0) + ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanP6) / (13 : Rat))) = N3.frac (35352662585561674404446692873759262398491140611195726313445868688570593463148533221668975351171862410265628653593561714308759911443403313812564816262745) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((92992189291 : Int) * 549755813888 - (46496094645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G039082P04AtanUp - q11EdgeS001G039082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt47 : ((35352662585561674404446692873759262398491140611195726313445868688570593463148533221668975351171862410265628653593561714308759911443403313812564816262745 : Int) * 1099511627776 + (1 : Int) * ((1 * 2 ^ 507 : Nat) : Int)) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanH0) + ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P04AtanUp - q11EdgeS001G039082P04AtanDown)) = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P04AtanSeries.lo = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_498d63829dc4d9aa
  have hBridge52 : q11EdgeS001G039082P04AtanSeries.hi = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5be4fecabed1893
  have hInt53 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt54 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt55 : (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * ((1 * 2 ^ 507 : Nat) : Int) = (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanH0) - ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanP6) / (13 : Rat))) = q11EdgeS001G039082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt58 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt59 : (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) = (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanH0) + ((q11EdgeS001G039082P04AtanDown * q11EdgeS001G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P04AtanUp - q11EdgeS001G039082P04AtanDown)) = q11EdgeS001G039082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_367175f3f11163c5 : q11EdgeS001G039082P04AtanShifted.lo = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a0d6280cdeca1d8 : q11EdgeS001G039082P04AtanShifted.hi = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanShifted_exact : atanS q11EdgeS001G039082P04AtanReduced = q11EdgeS001G039082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P04AtanReduced q11EdgeS001G039082P04AtanRatio q11EdgeS001G039082P04AtanIndex q11EdgeS001G039082P04AtanSeries q11EdgeS001G039082P04AtanShifted
    q11EdgeS001G039082P04AtanIndex_exact q11EdgeS001G039082P04AtanRatio_exact q11EdgeS001G039082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P04AtanSeries.lo = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_498d63829dc4d9aa
  have hBridge5 : q11EdgeS001G039082P04AtanSeries.hi = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5be4fecabed1893
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt8 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt9 : ((0 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * 1) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * 1 * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P04AtanSeries.lo) = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : ((0 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * 1) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * 1 * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P04AtanSeries.hi) = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P04AtanShifted.lo = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_367175f3f11163c5
  have hBridge17 : q11EdgeS001G039082P04AtanShifted.hi = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a0d6280cdeca1d8
  have hInt18 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * ((1 * 2 ^ 507 : Nat) : Int) = (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P04AtanSeries.lo) = q11EdgeS001G039082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) = (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P04AtanSeries.hi) = q11EdgeS001G039082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3fb199dcd448d657 : q11EdgeS001G039082P04AtanPositive.lo = N3.frac (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7704373f83cb88b : q11EdgeS001G039082P04AtanPositive.hi = N3.frac (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P04AtanPositive_exact : atanP q11EdgeS001G039082P04AtanMagnitude = q11EdgeS001G039082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P04AtanMagnitude q11EdgeS001G039082P04AtanReduced q11EdgeS001G039082P04AtanShifted q11EdgeS001G039082P04AtanPositive
    q11EdgeS001G039082P04AtanReduced_exact q11EdgeS001G039082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P04AtanMagnitude = N3.frac (201590817848673830779) (17049725550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17049725550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17049725549999999999 rfl
  have hInt7 : (1 : Int) * 17049725550000000000 < (201590817848673830779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184541092298673830778 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P04AtanShifted.lo = N3.frac (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_367175f3f11163c5
  have hBridge24 : q11EdgeS001G039082P04AtanShifted.hi = N3.frac (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673) (((1 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a0d6280cdeca1d8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt33 : ((157079632679489661923 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (35352662585942747225530188019191586279081126732502928235157901299759455396696552232755372521596704463862246325854282775236665993339820303031227937027673 : Int) * 100000000000000000000) * (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) = (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719 : Int) * 100000000000000000000 * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P04AtanShifted.hi) = N3.frac (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt42 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt43 : ((314159265358979323847 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (35352662585560944105221713318120562575632813841829812724445763230677561567371824271896561291966813597548302408860712715727895855748909296648372921731495 : Int) * 200000000000000000000) * (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) = (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233 : Int) * 200000000000000000000 * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P04AtanShifted.lo) = N3.frac (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P04AtanPositive.lo = N3.frac (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fb199dcd448d657
  have hBridge46 : q11EdgeS001G039082P04AtanPositive.hi = N3.frac (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7704373f83cb88b
  have hInt47 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt48 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt49 : (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) = (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P04AtanShifted.hi) = q11EdgeS001G039082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt52 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt53 : (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) = (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P04AtanShifted.lo) = q11EdgeS001G039082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P04AtanValue_exact : atanI q11EdgeS001G039082P04AtanArgument = q11EdgeS001G039082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P04AtanArgument q11EdgeS001G039082P04AtanMagnitude q11EdgeS001G039082P04AtanPositive q11EdgeS001G039082P04AtanValue
    q11EdgeS001G039082P04AtanMagnitude_exact q11EdgeS001G039082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P04AtanArgument = N3.frac (201590817848673830779) (17049725550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17049725550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17049725549999999999 rfl
  have hInt7 : (0 : Int) * 17049725550000000000 ≤ (201590817848673830779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201590817848673830779 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P04AtanPositive.lo = N3.frac (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fb199dcd448d657
  have hBridge10 : q11EdgeS001G039082P04AtanPositive.hi = N3.frac (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7704373f83cb88b
  have hInt11 : 0 < ((95367431640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt12 : (1634337417067 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) ≤ (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19814665135050746307947259591948380811298311658277564039293757423851650629047154273641054160184810128771085670727853303907311643791089045412614747848683066067406290944 rfl
  have hInt13 : (59394986164495796556737195664695397234060327168438877016672956733846066943150161402755683651261636654463462079118649229905560646473076307430453994817911813957333545719 : Int) * 1099511627776 < ((1634337417067 : Int)+1) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20143716308993954253737184949404147902283744567834066691703451659353107627845845663898863959027887102074699047626151469154422444903801006507899504951316933932593709055 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P04AtanPositive.lo) = N3.frac (1634337417067) 1099511627776 := root129_rdn_cert (1634337417067 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95367431640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt16 : ((1634337417069 : Int)-1) * ((95367431640625 * 2 ^ 507 : Nat) : Int) < (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19891242778737487685467301016718491433366115360836951705443911839070317694640420596865374212495027069636818583594146074825674955174960661403547349851051971383088119807 rfl
  have hInt17 : (59394986164532208139913183355632873821380345392834893992851201227192229290428187452983834673155031370863535776788837057977663919429213912318297513979664958369768148233 : Int) * 1099511627776 ≤ (1634337417069 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20067138665307212876217143524634037280215940865274679025553297244134440562252579340674543906717670161208966134759858698236059133519929390516966902948948028616911880192 rfl
  have hBridge18 : (rup q11EdgeS001G039082P04AtanPositive.hi) = N3.frac (1634337417069) 1099511627776 := root129_rup_cert (1634337417069 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P04AtanValue.lo = N3.frac (1634337417067) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082P04AtanValue.hi = N3.frac (1634337417069) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634337417067 : Int) * 1099511627776 = (1634337417067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P04AtanPositive.lo) = q11EdgeS001G039082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634337417069 : Int) * 1099511627776 = (1634337417069 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P04AtanPositive.hi) = q11EdgeS001G039082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P04 : EV := ⟨⟨((-673292969325 : Rat) / 1099511627776), ((-673292967907 : Rat) / 1099511627776)⟩, ⟨((1104926343797 : Rat) / 2199023255552), ((552463172759 : Rat) / 1099511627776)⟩, ⟨((1634337417067 : Rat) / 1099511627776), ((1634337417069 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082P04AtU_exact : edge q11EdgeS001G039082P04U q11EdgeS001G039082Y = q11EdgeS001G039082P04 := by
  refine q11Edge082_exact q11EdgeS001G039082P04U q11EdgeS001G039082Y q11EdgeS001G039082P04LogArgument q11EdgeS001G039082P04AtanArgument q11EdgeS001G039082P04LogValue q11EdgeS001G039082P04AtanValue q11EdgeS001G039082P04
    q11EdgeS001G039082P04LogArgument_exact q11EdgeS001G039082P04AtanArgument_exact q11EdgeS001G039082P04LogValue_exact q11EdgeS001G039082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P04U = N3.frac (8265223531795627061939) (5018636378809567805000) := rfl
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
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (8265223531795627061939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8265223531795627061939 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P04LogValue.lo = N3.frac (1104926343797) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082P04LogValue.hi = N3.frac (552463172759) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1104926343797 : Int) * (2199023255552 : Int) = (1104926343797 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.lo) = N3.frac (1104926343797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (552463172759 : Int) * (1099511627776 : Int) = (552463172759 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.hi) = N3.frac (552463172759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P04AtanValue.lo = N3.frac (1634337417067) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082P04AtanValue.hi = N3.frac (1634337417069) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1104926343797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1094096911755 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1094096911755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2207219621632303220159437340672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8265223531795627061939 : Int) * (-1094096911755 : Int) * (2207219621632303220159437340672000 : Int) = (-1808591108220469923656232800438589 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1808591108220469923656232800438589) (2207219621632303220159437340672000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1634337417067 : Int) * (8621951647001184453747802112 : Int) = (1785101845469715116306015625 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.lo) = N3.frac (1785101845469715116306015625) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2207219621632303220159437340672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2207219621632303220159437340672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1808591108220469923656232800438589 : Int) * 8621951647001184453747802112 + (1785101845469715116306015625 : Int) * 2207219621632303220159437340672000) * (2207219621632303220159437340672000 : Int) = (-1351605035780222853881892800438589 : Int) * 2207219621632303220159437340672000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.lo)) = N3.frac (-1351605035780222853881892800438589) (2207219621632303220159437340672000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((552463172759 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547048455017 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.hi) - (1 : Rat)) = N3.frac (-547048455017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8265223531795627061939 : Int) * (-547048455017 : Int) * (5518049054080758050398593351680000 : Int) = (-4521477763438949960030444914297963 : Int) * 5018636378809567805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4521477763438949960030444914297963) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1634337417069 : Int) * (8621951647001184453747802112 : Int) = (1785101845471899612392109375 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.hi) = N3.frac (1785101845471899612392109375) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4521477763438949960030444914297963 : Int) * 8621951647001184453747802112 + (1785101845471899612392109375 : Int) * 5518049054080758050398593351680000) * (5518049054080758050398593351680000 : Int) = (-3379012582336934208099494914297963 : Int) * 5518049054080758050398593351680000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.hi)) = N3.frac (-3379012582336934208099494914297963) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2207219621632303220159437340672000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-673292969325 : Int) * 2207219621632303220159437340672000 ≤ (-1351605035780222853881892800438589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264886180190613560164352771751936 rfl
  have hInt80 : (-1351605035780222853881892800438589 : Int) * 1099511627776 < ((-673292969325 : Int)+1) * 2207219621632303220159437340672000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1942333441441689659995084568920063 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.lo))) = N3.frac (-673292969325) 1099511627776 := root129_rdn_cert (-673292969325 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5518049054080758050398593351680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-673292967907 : Int)-1) * 5518049054080758050398593351680000 < (-3379012582336934208099494914297963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3097829234439583557837483474419711 rfl
  have hInt84 : (-3379012582336934208099494914297963 : Int) * 1099511627776 ≤ (-673292967907 : Int) * 5518049054080758050398593351680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2420219819641174492561109877260288 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.hi))) = N3.frac (-673292967907) 1099511627776 := root129_rup_cert (-673292967907 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P04.g.lo = N3.frac (-673292969325) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-673292969325 : Int) * 1099511627776 = (-673292969325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.lo))) = q11EdgeS001G039082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P04.g.hi = N3.frac (-673292967907) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-673292967907 : Int) * 1099511627776 = (-673292967907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P04AtanValue.hi))) = q11EdgeS001G039082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P04.l.lo = N3.frac (1104926343797) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1104926343797 : Int) * 2199023255552 = (1104926343797 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.lo) = q11EdgeS001G039082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P04.l.hi = N3.frac (552463172759) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (552463172759 : Int) * 1099511627776 = (552463172759 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P04LogValue.hi) = q11EdgeS001G039082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P04.a.lo = N3.frac (1634337417067) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1634337417067 : Int) * 1099511627776 = (1634337417067 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082P04AtanValue.lo = q11EdgeS001G039082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P04.a.hi = N3.frac (1634337417069) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1634337417069 : Int) * 1099511627776 = (1634337417069 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082P04AtanValue.hi = q11EdgeS001G039082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P04_exact : edge (q11EdgeS001G039082X - pinnedEdge 4) q11EdgeS001G039082Y = q11EdgeS001G039082P04 := by
  rw [q11EdgeS001G039082P04U_exact]
  exact q11EdgeS001G039082P04AtU_exact

end Li2Lean.P0.Q11Data
end
