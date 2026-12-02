/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082P07U : Rat := ((796583587578399115163 : Rat) / 628365285776035825625)
def q11EdgeS002G015082P07LogArgument : Rat := ((645575346460591473807921858283341336516569 : Rat) / 394842932368399171080358458903475406640625)
def q11EdgeS002G015082P07AtanArgument : Rat := ((796583587578399115163 : Rat) / 105023494806250000000)
theorem q11EdgeS002G015082P07U_exact : q11EdgeS002G015082X - pinnedEdge 7 = q11EdgeS002G015082P07U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (36 : Int) * 5026922286208286605000) * (628365285776035825625 : Int) = (796583587578399115163 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 7) = N3.frac (796583587578399115163) (628365285776035825625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P07U = N3.frac (796583587578399115163) (628365285776035825625) := rfl
  have hInt9 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (796583587578399115163 : Int) * 628365285776035825625 = (796583587578399115163 : Int) * 628365285776035825625 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 7) = q11EdgeS002G015082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P07LogArgument_exact : q11EdgeS002G015082P07U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P07LogArgument := by
  have hBridge1 : q11EdgeS002G015082P07U = N3.frac (796583587578399115163) (628365285776035825625) := rfl
  have hInt2 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (796583587578399115163 : Int) * (796583587578399115163 : Int) * (394842932368399171080358458903475406640625 : Int) = (634545411999273053082882795783341336516569 : Int) * 628365285776035825625 * 628365285776035825625 := rfl
  have hBridge6 : (q11EdgeS002G015082P07U * q11EdgeS002G015082P07U) = N3.frac (634545411999273053082882795783341336516569) (394842932368399171080358458903475406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07U ^ 2) = (q11EdgeS002G015082P07U * q11EdgeS002G015082P07U) := pow_two q11EdgeS002G015082P07U
  have hBridge8 : (q11EdgeS002G015082P07U ^ 2) = N3.frac (634545411999273053082882795783341336516569) (394842932368399171080358458903475406640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((634545411999273053082882795783341336516569 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 394842932368399171080358458903475406640625) * (394842932368399171080358458903475406640625 : Int) = (645575346460591473807921858283341336516569 : Int) * 394842932368399171080358458903475406640625 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P07U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (645575346460591473807921858283341336516569) (394842932368399171080358458903475406640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P07LogArgument = N3.frac (645575346460591473807921858283341336516569) (394842932368399171080358458903475406640625) := rfl
  have hInt23 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (645575346460591473807921858283341336516569 : Int) * 394842932368399171080358458903475406640625 = (645575346460591473807921858283341336516569 : Int) * 394842932368399171080358458903475406640625 := rfl
  have hBridge26 : ((q11EdgeS002G015082P07U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P07AtanArgument_exact : q11EdgeS002G015082P07U / q11EdgeS002G015082Y = q11EdgeS002G015082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P07U = N3.frac (796583587578399115163) (628365285776035825625) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105023494806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (796583587578399115163 : Int) * 1005384457241657321 * (105023494806250000000 : Int) = (796583587578399115163 : Int) * 628365285776035825625 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P07U / q11EdgeS002G015082Y) = N3.frac (796583587578399115163) (105023494806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P07AtanArgument = N3.frac (796583587578399115163) (105023494806250000000) := rfl
  have hInt10 : (105023494806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (105023494806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (796583587578399115163 : Int) * 105023494806250000000 = (796583587578399115163 : Int) * 105023494806250000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P07U / q11EdgeS002G015082Y) = q11EdgeS002G015082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P07LogK : Int := 1
def q11EdgeS002G015082P07LogDown : Rat := ((898860713779 : Rat) / 1099511627776)
def q11EdgeS002G015082P07LogUp : Rat := ((224715178445 : Rat) / 274877906944)
def q11EdgeS002G015082P07LogY : Rat := ((-200650913997 : Rat) / 1998372341555)
theorem q11EdgeS002G015082P07LogK_exact : logRed q11EdgeS002G015082P07LogArgument = q11EdgeS002G015082P07LogK := by
  have hBridge1 : q11EdgeS002G015082P07LogArgument = N3.frac (645575346460591473807921858283341336516569) (394842932368399171080358458903475406640625) := rfl
  have hInt2 : (394842932368399171080358458903475406640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10264035572099100974124533807504139471779 : Int) * 645575346460591473807921858283341336516569 + (-16781884079311011055516635679015256298186 : Int) * 394842932368399171080358458903475406640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P07LogArgument.num = (645575346460591473807921858283341336516569 : Int) ∧ q11EdgeS002G015082P07LogArgument.den = (394842932368399171080358458903475406640625 : Nat) := N3.canonical hInt2 (10264035572099100974124533807504139471779) (-16781884079311011055516635679015256298186) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 645575346460591473807921858283341336516569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (645575346460591473807921858283341336516569 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 645575346460591473807921858283341336516569 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394842932368399171080358458903475406640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394842932368399171080358458903475406640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394842932368399171080358458903475406640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (645575346460591473807921858283341336516569 : Int) * 1 * (394842932368399171080358458903475406640625 : Int) = (645575346460591473807921858283341336516569 : Int) * 394842932368399171080358458903475406640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P07LogArgument / pow2z (0 : Int)) = N3.frac (645575346460591473807921858283341336516569) (394842932368399171080358458903475406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (394842932368399171080358458903475406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394842932368399171080358458903475406640624 rfl
  have hInt41 : (4 : Int) * 394842932368399171080358458903475406640625 < (645575346460591473807921858283341336516569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357354309908177737102331739236122382987206 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 645575346460591473807921858283341336516569 : Int) - (Nat.log2 394842932368399171080358458903475406640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G015082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G015082P07LogDown_exact : rdn (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK) = q11EdgeS002G015082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogArgument = N3.frac (645575346460591473807921858283341336516569) (394842932368399171080358458903475406640625) := rfl
  have hInt10 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (789685864736798342160716917806950813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645575346460591473807921858283341336516569 : Int) * 1 * (789685864736798342160716917806950813281250 : Int) = (645575346460591473807921858283341336516569 : Int) * 394842932368399171080358458903475406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK) = N3.frac (645575346460591473807921858283341336516569) (789685864736798342160716917806950813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (789685864736798342160716917806950813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898860713779 : Int) * 789685864736798342160716917806950813281250 ≤ (645575346460591473807921858283341336516569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434687800529153690610738584031242707276794 rfl
  have hInt18 : (645575346460591473807921858283341336516569 : Int) * 1099511627776 < ((898860713779 : Int)+1) * 789685864736798342160716917806950813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354998064207644651549978333775708106004455 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK)) = N3.frac (898860713779) 1099511627776 := root129_rdn_cert (898860713779 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P07LogDown = N3.frac (898860713779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898860713779 : Int) * 1099511627776 = (898860713779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK)) = q11EdgeS002G015082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P07LogUp_exact : rup (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK) = q11EdgeS002G015082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogArgument = N3.frac (645575346460591473807921858283341336516569) (394842932368399171080358458903475406640625) := rfl
  have hInt10 : (394842932368399171080358458903475406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (789685864736798342160716917806950813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645575346460591473807921858283341336516569 : Int) * 1 * (789685864736798342160716917806950813281250 : Int) = (645575346460591473807921858283341336516569 : Int) * 394842932368399171080358458903475406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK) = N3.frac (645575346460591473807921858283341336516569) (789685864736798342160716917806950813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (789685864736798342160716917806950813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898860713780 : Int)-1) * 789685864736798342160716917806950813281250 < (645575346460591473807921858283341336516569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434687800529153690610738584031242707276793 rfl
  have hInt18 : (645575346460591473807921858283341336516569 : Int) * 1099511627776 ≤ (898860713780 : Int) * 789685864736798342160716917806950813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354998064207644651549978333775708106004456 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK)) = N3.frac (898860713780) 1099511627776 := root129_rup_cert (898860713780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P07LogUp = N3.frac (224715178445) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898860713780 : Int) * 274877906944 = (224715178445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P07LogArgument / pow2z q11EdgeS002G015082P07LogK)) = q11EdgeS002G015082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P07LogY_exact : logCoordinate q11EdgeS002G015082P07LogDown = q11EdgeS002G015082P07LogY := by
  have hBridge1 : q11EdgeS002G015082P07LogDown = N3.frac (898860713779) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((898860713779 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-200650913997 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P07LogDown - (1 : Rat)) = N3.frac (-200650913997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((898860713779 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1998372341555 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P07LogDown + (1 : Rat)) = N3.frac (1998372341555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-200650913997 : Int) * 1099511627776 * (1998372341555 : Int) = (-200650913997 : Int) * 1099511627776 * (1998372341555 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P07LogDown - (1 : Rat)) / (q11EdgeS002G015082P07LogDown + (1 : Rat))) = N3.frac (-200650913997) (1998372341555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P07LogDown = ((q11EdgeS002G015082P07LogDown - (1 : Rat)) / (q11EdgeS002G015082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P07LogDown = N3.frac (-200650913997) (1998372341555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt23 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-200650913997 : Int) * 1998372341555 = (-200650913997 : Int) * 1998372341555 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P07LogDown = q11EdgeS002G015082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P07LogH0 : Rat := ((78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668 : Rat) / 78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125)
def q11EdgeS002G015082P07LogH1 : Rat := ((19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181 : Rat) / 58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375)
def q11EdgeS002G015082P07LogH2 : Rat := ((987915819245730949890495906606094313106618802132142773410166833357141864928 : Rat) / 4903985603003151746524074999854539147654319759021513139447684454141324953125)
def q11EdgeS002G015082P07LogH3 : Rat := ((176814681754194315249444714312703493340738064611367 : Rat) / 1227994342790481791893966547477689550434592847348125)
def q11EdgeS002G015082P07LogH4 : Rat := ((44290759274002632792642356 : Rat) / 395355709533709344401984475)
def q11EdgeS002G015082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P07LogP1 : Rat := ((40260789287831490516009 : Rat) / 3993492015492013579818025)
def q11EdgeS002G015082P07LogP2 : Rat := ((1620931154079166897288045874869378913085288081 : Rat) / 15947978477798464829791773343866098057592114900625)
def q11EdgeS002G015082P07LogP3 : Rat := ((65259967644462857849939937080768501835490274206748217995697107388729 : Rat) / 63688124714326646058754220777331677242263892974305365447372525378458765625)
def q11EdgeS002G015082P07LogP4 : Rat := ((2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561 : Rat) / 254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625)
def q11EdgeS002G015082P07LogP5 : Rat := ((105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049 : Rat) / 1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625)
def q11EdgeS002G015082P07LogP6 : Rat := ((4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441 : Rat) / 4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625)
theorem q11EdgeS002G015082P07LogH6_exact : hsum (q11EdgeS002G015082P07LogY ^ 2) 6 0 = q11EdgeS002G015082P07LogH6 := by
  have hBridge1 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt2 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge6 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge8 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P07LogH5_exact : hsum (q11EdgeS002G015082P07LogY ^ 2) 5 1 = q11EdgeS002G015082P07LogH5 := by
  have hBridge1 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt2 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge6 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge8 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40260789287831490516009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3993492015492013579818025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH6)) = q11EdgeS002G015082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 5 0 q11EdgeS002G015082P07LogH6 q11EdgeS002G015082P07LogH5 q11EdgeS002G015082P07LogH6_exact hBridge32
theorem q11EdgeS002G015082P07LogH4_exact : hsum (q11EdgeS002G015082P07LogY ^ 2) 4 2 = q11EdgeS002G015082P07LogH4 := by
  have hBridge1 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt2 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge6 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge8 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogH4 = N3.frac (44290759274002632792642356) (395355709533709344401984475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43928412170412149377998275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40260789287831490516009 : Int) * (1 : Int) * (43928412170412149377998275 : Int) = (40260789287831490516009 : Int) * 3993492015492013579818025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH5) = N3.frac (40260789287831490516009) (43928412170412149377998275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43928412170412149377998275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395355709533709344401984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43928412170412149377998275 + (40260789287831490516009 : Int) * 9) * (395355709533709344401984475 : Int) = (44290759274002632792642356 : Int) * 9 * 43928412170412149377998275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH5)) = N3.frac (44290759274002632792642356) (395355709533709344401984475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395355709533709344401984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395355709533709344401984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44290759274002632792642356 : Int) * 395355709533709344401984475 = (44290759274002632792642356 : Int) * 395355709533709344401984475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH5)) = q11EdgeS002G015082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 4 1 q11EdgeS002G015082P07LogH5 q11EdgeS002G015082P07LogH4 q11EdgeS002G015082P07LogH5_exact hBridge32
theorem q11EdgeS002G015082P07LogH3_exact : hsum (q11EdgeS002G015082P07LogY ^ 2) 3 3 = q11EdgeS002G015082P07LogH3 := by
  have hBridge1 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt2 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge6 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge8 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogH3 = N3.frac (176814681754194315249444714312703493340738064611367) (1227994342790481791893966547477689550434592847348125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P07LogH4 = N3.frac (44290759274002632792642356) (395355709533709344401984475) := rfl
  have hInt19 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395355709533709344401984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175427763255783113127709506782527078633513263906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40260789287831490516009 : Int) * (44290759274002632792642356 : Int) * (175427763255783113127709506782527078633513263906875 : Int) = (198131214058743160247886790025202101032114386356 : Int) * 3993492015492013579818025 * 395355709533709344401984475 := rfl
  have hBridge23 : ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH4) = N3.frac (198131214058743160247886790025202101032114386356) (175427763255783113127709506782527078633513263906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175427763255783113127709506782527078633513263906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1227994342790481791893966547477689550434592847348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175427763255783113127709506782527078633513263906875 + (198131214058743160247886790025202101032114386356 : Int) * 7) * (1227994342790481791893966547477689550434592847348125 : Int) = (176814681754194315249444714312703493340738064611367 : Int) * 7 * 175427763255783113127709506782527078633513263906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH4)) = N3.frac (176814681754194315249444714312703493340738064611367) (1227994342790481791893966547477689550434592847348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1227994342790481791893966547477689550434592847348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1227994342790481791893966547477689550434592847348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176814681754194315249444714312703493340738064611367 : Int) * 1227994342790481791893966547477689550434592847348125 = (176814681754194315249444714312703493340738064611367 : Int) * 1227994342790481791893966547477689550434592847348125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH4)) = q11EdgeS002G015082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 3 2 q11EdgeS002G015082P07LogH4 q11EdgeS002G015082P07LogH3 q11EdgeS002G015082P07LogH4_exact hBridge32
theorem q11EdgeS002G015082P07LogH2_exact : hsum (q11EdgeS002G015082P07LogY ^ 2) 2 4 = q11EdgeS002G015082P07LogH2 := by
  have hBridge1 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt2 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge6 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge8 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogH2 = N3.frac (987915819245730949890495906606094313106618802132142773410166833357141864928) (4903985603003151746524074999854539147654319759021513139447684454141324953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P07LogH3 = N3.frac (176814681754194315249444714312703493340738064611367) (1227994342790481791893966547477689550434592847348125) := rfl
  have hInt19 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1227994342790481791893966547477689550434592847348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40260789287831490516009 : Int) * (176814681754194315249444714312703493340738064611367 : Int) * (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) = (7118698645100600585680906635186483575754850327840145520629942528876874303 : Int) * 3993492015492013579818025 * 1227994342790481791893966547477689550434592847348125 := rfl
  have hBridge23 : ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH3) = N3.frac (7118698645100600585680906635186483575754850327840145520629942528876874303) (4903985603003151746524074999854539147654319759021513139447684454141324953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4903985603003151746524074999854539147654319759021513139447684454141324953125 + (7118698645100600585680906635186483575754850327840145520629942528876874303 : Int) * 5) * (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) = (987915819245730949890495906606094313106618802132142773410166833357141864928 : Int) * 5 * 4903985603003151746524074999854539147654319759021513139447684454141324953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH3)) = N3.frac (987915819245730949890495906606094313106618802132142773410166833357141864928) (4903985603003151746524074999854539147654319759021513139447684454141324953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (987915819245730949890495906606094313106618802132142773410166833357141864928 : Int) * 4903985603003151746524074999854539147654319759021513139447684454141324953125 = (987915819245730949890495906606094313106618802132142773410166833357141864928 : Int) * 4903985603003151746524074999854539147654319759021513139447684454141324953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH3)) = q11EdgeS002G015082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 2 3 q11EdgeS002G015082P07LogH3 q11EdgeS002G015082P07LogH2 q11EdgeS002G015082P07LogH3_exact hBridge32
theorem q11EdgeS002G015082P07LogH1_exact : hsum (q11EdgeS002G015082P07LogY ^ 2) 1 5 = q11EdgeS002G015082P07LogH1 := by
  have hBridge1 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt2 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge6 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge8 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogH1 = N3.frac (19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181) (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P07LogH2 = N3.frac (987915819245730949890495906606094313106618802132142773410166833357141864928) (4903985603003151746524074999854539147654319759021513139447684454141324953125) := rfl
  have hInt19 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4903985603003151746524074999854539147654319759021513139447684454141324953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19584027349680874031486834179164292405455644675098157641308426516461769479266363534462995829155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40260789287831490516009 : Int) * (987915819245730949890495906606094313106618802132142773410166833357141864928 : Int) * (19584027349680874031486834179164292405455644675098157641308426516461769479266363534462995829155078125 : Int) = (39774270632767795682153698220498824613463385589983689409684630165375611425307330829390399299632352 : Int) * 3993492015492013579818025 * 4903985603003151746524074999854539147654319759021513139447684454141324953125 := rfl
  have hBridge23 : ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH2) = N3.frac (39774270632767795682153698220498824613463385589983689409684630165375611425307330829390399299632352) (19584027349680874031486834179164292405455644675098157641308426516461769479266363534462995829155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19584027349680874031486834179164292405455644675098157641308426516461769479266363534462995829155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19584027349680874031486834179164292405455644675098157641308426516461769479266363534462995829155078125 + (39774270632767795682153698220498824613463385589983689409684630165375611425307330829390399299632352 : Int) * 3) * (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 : Int) = (19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181 : Int) * 3 * 19584027349680874031486834179164292405455644675098157641308426516461769479266363534462995829155078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH2)) = N3.frac (19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181) (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181 : Int) * 58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 = (19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181 : Int) * 58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH2)) = q11EdgeS002G015082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 1 4 q11EdgeS002G015082P07LogH2 q11EdgeS002G015082P07LogH1 q11EdgeS002G015082P07LogH2_exact hBridge32
theorem q11EdgeS002G015082P07LogH0_exact : hsum (q11EdgeS002G015082P07LogY ^ 2) 0 6 = q11EdgeS002G015082P07LogH0 := by
  have hBridge1 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt2 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge6 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge8 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P07LogH0 = N3.frac (78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668) (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P07LogH1 = N3.frac (19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181) (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375) := rfl
  have hInt19 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40260789287831490516009 : Int) * (19703350161579177418533295273825788879296034831868108709537480406957896313542285526951167027053975181 : Int) * (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) = (264424143039899938002438364457099687554355367135757250382971879053915699614542396894885029687469387161946180744448123057543 : Int) * 3993492015492013579818025 * 58752082049042622094460502537492877216366934025294472923925279549385308437799090603388987487465234375 := rfl
  have hBridge23 : ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH1) = N3.frac (264424143039899938002438364457099687554355367135757250382971879053915699614542396894885029687469387161946180744448123057543) (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 + (264424143039899938002438364457099687554355367135757250382971879053915699614542396894885029687469387161946180744448123057543 : Int) * 1) * (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) = (78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668 : Int) * 1 * 78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH1)) = N3.frac (78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668) (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668 : Int) * 78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 = (78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668 : Int) * 78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P07LogY ^ 2) * q11EdgeS002G015082P07LogH1)) = q11EdgeS002G015082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 0 5 q11EdgeS002G015082P07LogH1 q11EdgeS002G015082P07LogH0 q11EdgeS002G015082P07LogH1_exact hBridge32
theorem q11EdgeS002G015082P07LogP0_exact : (q11EdgeS002G015082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P07LogP0 := by
  have hBridge1 : q11EdgeS002G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P07LogP1_exact : (q11EdgeS002G015082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P07LogP1 := by
  have hBridge1 : q11EdgeS002G015082P07LogP1 = N3.frac (40260789287831490516009) (3993492015492013579818025) := rfl
  have hBridge2 : q11EdgeS002G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt4 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge8 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge10 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40260789287831490516009 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1 * 3993492015492013579818025 := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogP0 * (q11EdgeS002G015082P07LogY ^ 2)) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40260789287831490516009 : Int) * 3993492015492013579818025 = (40260789287831490516009 : Int) * 3993492015492013579818025 := rfl
  have hBridge19 : (q11EdgeS002G015082P07LogP0 * (q11EdgeS002G015082P07LogY ^ 2)) = q11EdgeS002G015082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 0 q11EdgeS002G015082P07LogP0 q11EdgeS002G015082P07LogP1 q11EdgeS002G015082P07LogP0_exact hBridge19
theorem q11EdgeS002G015082P07LogP2_exact : (q11EdgeS002G015082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P07LogP2 := by
  have hBridge1 : q11EdgeS002G015082P07LogP2 = N3.frac (1620931154079166897288045874869378913085288081) (15947978477798464829791773343866098057592114900625) := rfl
  have hBridge2 : q11EdgeS002G015082P07LogP1 = N3.frac (40260789287831490516009) (3993492015492013579818025) := rfl
  have hBridge3 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt4 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge8 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge10 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge9.trans hBridge8
  have hInt11 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15947978477798464829791773343866098057592114900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40260789287831490516009 : Int) * (40260789287831490516009 : Int) * (15947978477798464829791773343866098057592114900625 : Int) = (1620931154079166897288045874869378913085288081 : Int) * 3993492015492013579818025 * 3993492015492013579818025 := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogP1 * (q11EdgeS002G015082P07LogY ^ 2)) = N3.frac (1620931154079166897288045874869378913085288081) (15947978477798464829791773343866098057592114900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15947978477798464829791773343866098057592114900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15947978477798464829791773343866098057592114900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1620931154079166897288045874869378913085288081 : Int) * 15947978477798464829791773343866098057592114900625 = (1620931154079166897288045874869378913085288081 : Int) * 15947978477798464829791773343866098057592114900625 := rfl
  have hBridge19 : (q11EdgeS002G015082P07LogP1 * (q11EdgeS002G015082P07LogY ^ 2)) = q11EdgeS002G015082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 1 q11EdgeS002G015082P07LogP1 q11EdgeS002G015082P07LogP2 q11EdgeS002G015082P07LogP1_exact hBridge19
theorem q11EdgeS002G015082P07LogP3_exact : (q11EdgeS002G015082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P07LogP3 := by
  have hBridge1 : q11EdgeS002G015082P07LogP3 = N3.frac (65259967644462857849939937080768501835490274206748217995697107388729) (63688124714326646058754220777331677242263892974305365447372525378458765625) := rfl
  have hBridge2 : q11EdgeS002G015082P07LogP2 = N3.frac (1620931154079166897288045874869378913085288081) (15947978477798464829791773343866098057592114900625) := rfl
  have hBridge3 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt4 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge8 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge10 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge9.trans hBridge8
  have hInt11 : (15947978477798464829791773343866098057592114900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63688124714326646058754220777331677242263892974305365447372525378458765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1620931154079166897288045874869378913085288081 : Int) * (40260789287831490516009 : Int) * (63688124714326646058754220777331677242263892974305365447372525378458765625 : Int) = (65259967644462857849939937080768501835490274206748217995697107388729 : Int) * 15947978477798464829791773343866098057592114900625 * 3993492015492013579818025 := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogP2 * (q11EdgeS002G015082P07LogY ^ 2)) = N3.frac (65259967644462857849939937080768501835490274206748217995697107388729) (63688124714326646058754220777331677242263892974305365447372525378458765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63688124714326646058754220777331677242263892974305365447372525378458765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63688124714326646058754220777331677242263892974305365447372525378458765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65259967644462857849939937080768501835490274206748217995697107388729 : Int) * 63688124714326646058754220777331677242263892974305365447372525378458765625 = (65259967644462857849939937080768501835490274206748217995697107388729 : Int) * 63688124714326646058754220777331677242263892974305365447372525378458765625 := rfl
  have hBridge19 : (q11EdgeS002G015082P07LogP2 * (q11EdgeS002G015082P07LogY ^ 2)) = q11EdgeS002G015082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 2 q11EdgeS002G015082P07LogP2 q11EdgeS002G015082P07LogP3 q11EdgeS002G015082P07LogP2_exact hBridge19
theorem q11EdgeS002G015082P07LogP4_exact : (q11EdgeS002G015082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P07LogP4 := by
  have hBridge1 : q11EdgeS002G015082P07LogP4 = N3.frac (2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561) (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625) := rfl
  have hBridge2 : q11EdgeS002G015082P07LogP3 = N3.frac (65259967644462857849939937080768501835490274206748217995697107388729) (63688124714326646058754220777331677242263892974305365447372525378458765625) := rfl
  have hBridge3 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt4 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge8 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge10 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge9.trans hBridge8
  have hInt11 : (63688124714326646058754220777331677242263892974305365447372525378458765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65259967644462857849939937080768501835490274206748217995697107388729 : Int) * (40260789287831490516009 : Int) * (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 : Int) = (2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561 : Int) * 63688124714326646058754220777331677242263892974305365447372525378458765625 * 3993492015492013579818025 := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogP3 * (q11EdgeS002G015082P07LogY ^ 2)) = N3.frac (2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561) (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561 : Int) * 254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 = (2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561 : Int) * 254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 := rfl
  have hBridge19 : (q11EdgeS002G015082P07LogP3 * (q11EdgeS002G015082P07LogY ^ 2)) = q11EdgeS002G015082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 3 q11EdgeS002G015082P07LogP3 q11EdgeS002G015082P07LogP4 q11EdgeS002G015082P07LogP3_exact hBridge19
theorem q11EdgeS002G015082P07LogP5_exact : (q11EdgeS002G015082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P07LogP5 := by
  have hBridge1 : q11EdgeS002G015082P07LogP5 = N3.frac (105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049) (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625) := rfl
  have hBridge2 : q11EdgeS002G015082P07LogP4 = N3.frac (2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561) (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625) := rfl
  have hBridge3 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt4 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge8 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge10 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge9.trans hBridge8
  have hInt11 : (254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2627417806264419896365690738340139926998291862877206749917172692184212475310545962760662561 : Int) * (40260789287831490516009 : Int) * (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 : Int) = (105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049 : Int) * 254338017528323039369958885443692109161761619157118930406602941772230772458004721226792153625390625 * 3993492015492013579818025 := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogP4 * (q11EdgeS002G015082P07LogY ^ 2)) = N3.frac (105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049) (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049 : Int) * 1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 = (105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049 : Int) * 1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 := rfl
  have hBridge19 : (q11EdgeS002G015082P07LogP4 * (q11EdgeS002G015082P07LogY ^ 2)) = q11EdgeS002G015082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 4 q11EdgeS002G015082P07LogP4 q11EdgeS002G015082P07LogP5 q11EdgeS002G015082P07LogP4_exact hBridge19
theorem q11EdgeS002G015082P07LogP6_exact : (q11EdgeS002G015082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P07LogP6 := by
  have hBridge1 : q11EdgeS002G015082P07LogP6 = N3.frac (4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441) (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625) := rfl
  have hBridge2 : q11EdgeS002G015082P07LogP5 = N3.frac (105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049) (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625) := rfl
  have hBridge3 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hInt4 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge8 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge10 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge9.trans hBridge8
  have hInt11 : (1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105781914669108271040371489204845980230759946248282991805074748974712297996349195448014845216026159018012617439049 : Int) * (40260789287831490516009 : Int) * (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 : Int) = (4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441 : Int) * 1015696842235425852552391249154862000646615944305238740767488648031920390207469013665722077297301352469252293148707041015625 * 3993492015492013579818025 := rfl
  have hBridge15 : (q11EdgeS002G015082P07LogP5 * (q11EdgeS002G015082P07LogY ^ 2)) = N3.frac (4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441) (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441 : Int) * 4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 = (4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441 : Int) * 4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 := rfl
  have hBridge19 : (q11EdgeS002G015082P07LogP5 * (q11EdgeS002G015082P07LogY ^ 2)) = q11EdgeS002G015082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07LogY ^ 2) 5 q11EdgeS002G015082P07LogP5 q11EdgeS002G015082P07LogP6 q11EdgeS002G015082P07LogP5_exact hBridge19
def q11EdgeS002G015082P07LogPositive : QI := ⟨((270289580577 : Rat) / 549755813888), ((540579161157 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P07LogPositive_exact : logPos q11EdgeS002G015082P07LogArgument q11EdgeS002G015082P07LogK = q11EdgeS002G015082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P07LogArgument q11EdgeS002G015082P07LogK q11EdgeS002G015082P07LogDown q11EdgeS002G015082P07LogUp q11EdgeS002G015082P07LogY q11EdgeS002G015082P07LogH0 q11EdgeS002G015082P07LogP6 q11EdgeS002G015082P07LogPositive
    q11EdgeS002G015082P07LogDown_exact q11EdgeS002G015082P07LogUp_exact q11EdgeS002G015082P07LogY_exact q11EdgeS002G015082P07LogH0_exact q11EdgeS002G015082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P07LogDown = N3.frac (898860713779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P07LogUp = N3.frac (224715178445) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082P07LogY = N3.frac (-200650913997) (1998372341555) := rfl
  have hBridge7 : q11EdgeS002G015082P07LogH0 = N3.frac (78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668) (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125) := rfl
  have hBridge8 : q11EdgeS002G015082P07LogP6 = N3.frac (4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441) (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (898860713779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898860713778 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1998372341555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998372341554 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-200650913997 : Int) * 1 < (0 : Int) * 1998372341555 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200650913996 rfl
  have hBridge16 : q11EdgeS002G015082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082P07LogY) = N3.frac (200650913997) (1998372341555) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-200650913997) (1998372341555))
  have hInt18 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-200650913997 : Int) * (78473080995167690584536564549381473737343783078639140289479597777511785745589656449155484981579673527294372753194890281260668 : Int) * (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 : Int) = (-15745695425841007456070952871499781146416881585734646026022388457541669662292200678232273620319768202128480819403368036805085435606769996 : Int) * 1998372341555 * 78208656852127790646534126184924374049789427711503383039096625898457870045975114052260599951892204140132426572450442158203125 := rfl
  have hBridge22 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0) = N3.frac (-15745695425841007456070952871499781146416881585734646026022388457541669662292200678232273620319768202128480819403368036805085435606769996) (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15745695425841007456070952871499781146416881585734646026022388457541669662292200678232273620319768202128480819403368036805085435606769996 : Int) * (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 : Int) = (-31491390851682014912141905742999562292833763171469292052044776915083339324584401356464547240639536404256961638806736073610170871213539992 : Int) * 1 * 156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) = N3.frac (-31491390851682014912141905742999562292833763171469292052044776915083339324584401356464547240639536404256961638806736073610170871213539992) (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8105752388133028956027084570242886365337610282719252058886830684095256974120905490118741385970507323628103424753861264183517068853651393170892069750770263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200650913997 : Int) * (4258863376956339087357917639857947510189582988987011719210256174241571042448366925557807815011571041287526684259222954668130565116235441 : Int) * (8105752388133028956027084570242886365337610282719252058886830684095256974120905490118741385970507323628103424753861264183517068853651393170892069750770263671875 : Int) = (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677 : Int) * 1998372341555 * 4056177229627624531650657466328879434548319840133803446998654076653377760885593058169352054040722400908921753460863022929888565309943528398681640625 := rfl
  have hBridge32 : ((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) = N3.frac (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677) (8105752388133028956027084570242886365337610282719252058886830684095256974120905490118741385970507323628103424753861264183517068853651393170892069750770263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1998372341555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-200650913997 : Int) * (-200650913997 : Int) * (3993492015492013579818025 : Int) = (40260789287831490516009 : Int) * 1998372341555 * 1998372341555 := rfl
  have hBridge37 : (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) = N3.frac (40260789287831490516009) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082P07LogY ^ 2) = (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogY) := pow_two q11EdgeS002G015082P07LogY
  have hBridge39 : (q11EdgeS002G015082P07LogY ^ 2) = N3.frac (40260789287831490516009) (3993492015492013579818025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3993492015492013579818025 - (40260789287831490516009 : Int) * 1) * (3993492015492013579818025 : Int) = (3953231226204182089302016 : Int) * 1 * 3993492015492013579818025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2)) = N3.frac (3953231226204182089302016) (3993492015492013579818025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8105752388133028956027084570242886365337610282719252058886830684095256974120905490118741385970507323628103424753861264183517068853651393170892069750770263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3993492015492013579818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8024033434482447050597903465179529250360298693319590734734030133467695232697636374399278260868385351273953109949971657521578016685054229359688364851200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3953231226204182089302016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677 : Int) * 3993492015492013579818025 * (8024033434482447050597903465179529250360298693319590734734030133467695232697636374399278260868385351273953109949971657521578016685054229359688364851200000000000 : Int) = (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677 : Int) * 8105752388133028956027084570242886365337610282719252058886830684095256974120905490118741385970507323628103424753861264183517068853651393170892069750770263671875 * (3953231226204182089302016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))) = N3.frac (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677) (8024033434482447050597903465179529250360298693319590734734030133467695232697636374399278260868385351273953109949971657521578016685054229359688364851200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8024033434482447050597903465179529250360298693319590734734030133467695232697636374399278260868385351273953109949971657521578016685054229359688364851200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677 : Int) * (4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 : Int) = (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677 : Int) * 1 * 8024033434482447050597903465179529250360298693319590734734030133467695232697636374399278260868385351273953109949971657521578016685054229359688364851200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2)))) = N3.frac (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677) (4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G015082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G015082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G015082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((224715178445 : Int) * 1099511627776 - (898860713779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G015082P07LogUp - q11EdgeS002G015082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898860713779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (898860713779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (898860713779 : Int) = (1 : Int) * 1099511627776 * (898860713779 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082P07LogUp - q11EdgeS002G015082P07LogDown) / q11EdgeS002G015082P07LogDown) = N3.frac (1) (898860713779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8826436777930691755657693811697482175396328562651549808207433146814464755967400011839206086955223886401348420944968823273735818353559652295657201336320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31491390851682014912141905742999562292833763171469292052044776915083339324584401356464547240639536404256961638806736073610170871213539992 : Int) * 4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 - (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677 : Int) * 156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375) * (8826436777930691755657693811697482175396328562651549808207433146814464755967400011839206086955223886401348420944968823273735818353559652295657201336320000000000 : Int) = (-1778467852451452197944182137996372298535297952545866220651208707011187925390086814066150569667950737701988159510681348816445213597840394572149249320317541640659 : Int) * 156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 * 4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) = N3.frac (-1778467852451452197944182137996372298535297952545866220651208707011187925390086814066150569667950737701988159510681348816445213597840394572149249320317541640659) (8826436777930691755657693811697482175396328562651549808207433146814464755967400011839206086955223886401348420944968823273735818353559652295657201336320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8826436777930691755657693811697482175396328562651549808207433146814464755967400011839206086955223886401348420944968823273735818353559652295657201336320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1778467852451452197944182137996372298535297952545866220651208707011187925390086814066150569667950737701988159510681348816445213597840394572149249320317541640659 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8826436777930691755657693811697482175396328562651549808207433146814464755967400011839206086955223886401348420944968823273735818353559652295657201336320000000000) * (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 : Int) = (211892183328213618193710306884169277644947527524982827790870671926420042135276959557791452135654843800660131501967237618931546300603130618938756496128105659402879310553 : Int) * 8826436777930691755657693811697482175396328562651549808207433146814464755967400011839206086955223886401348420944968823273735818353559652295657201336320000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) + ((q11EdgeS002G015082P07LogK : Rat) * L2.lo)) = N3.frac (211892183328213618193710306884169277644947527524982827790870671926420042135276959557791452135654843800660131501967237618931546300603130618938756496128105659402879310553) (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6304597698521922682612638436926772982425948973322535577291023676296046254262428579885147204968017061715248872103549159481239870252542608782612286668800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31491390851682014912141905742999562292833763171469292052044776915083339324584401356464547240639536404256961638806736073610170871213539992 : Int) * 4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 + (854544829174639385841423002312146245163990297488527086621288224378083717940472908293198997141741226565239252872139918731163295697904765780494367677 : Int) * 156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375) * (6304597698521922682612638436926772982425948973322535577291023676296046254262428579885147204968017061715248872103549159481239870252542608782612286668800000000000 : Int) = (-1270334180319780143354152660499050026660803220762246188101613705592895898002016604076580349193900472938974641509853068645576998539588054336484620250630976016343 : Int) * 156290016723458108378403229089383160310470376810520420573143596408601109427293184171874199766931944340466502637371892949883466657568359375 * 4012016717241223525298951732589764625180149346659795367367015066733847616348818187199639130434192675636976554974985828760789008342527114679844182425600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) = N3.frac (-1270334180319780143354152660499050026660803220762246188101613705592895898002016604076580349193900472938974641509853068645576998539588054336484620250630976016343) (6304597698521922682612638436926772982425948973322535577291023676296046254262428579885147204968017061715248872103549159481239870252542608782612286668800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6304597698521922682612638436926772982425948973322535577291023676296046254262428579885147204968017061715248872103549159481239870252542608782612286668800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898860713779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44132183889653458778288469058487410876981642813257749041037165734072323779837000059196030434776119432006742104724844116368679091767798261478286006681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1270334180319780143354152660499050026660803220762246188101613705592895898002016604076580349193900472938974641509853068645576998539588054336484620250630976016343 : Int) * 898860713779 + (1 : Int) * 6304597698521922682612638436926772982425948973322535577291023676296046254262428579885147204968017061715248872103549159481239870252542608782612286668800000000000) * (44132183889653458778288469058487410876981642813257749041037165734072323779837000059196030434776119432006742104724844116368679091767798261478286006681600000000000 : Int) = (-8892339262189363091852569284411383341431404741680658047698963541794252647569370001840781693485758293446411992872057493358462256329117297837057253524016832114401 : Int) * 6304597698521922682612638436926772982425948973322535577291023676296046254262428579885147204968017061715248872103549159481239870252542608782612286668800000000000 * 898860713779 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) + ((q11EdgeS002G015082P07LogUp - q11EdgeS002G015082P07LogDown) / q11EdgeS002G015082P07LogDown)) = N3.frac (-8892339262189363091852569284411383341431404741680658047698963541794252647569370001840781693485758293446411992872057493358462256329117297837057253524016832114401) (44132183889653458778288469058487410876981642813257749041037165734072323779837000059196030434776119432006742104724844116368679091767798261478286006681600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44132183889653458778288469058487410876981642813257749041037165734072323779837000059196030434776119432006742104724844116368679091767798261478286006681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8892339262189363091852569284411383341431404741680658047698963541794252647569370001840781693485758293446411992872057493358462256329117297837057253524016832114401 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44132183889653458778288469058487410876981642813257749041037165734072323779837000059196030434776119432006742104724844116368679091767798261478286006681600000000000) * (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 : Int) = (211892183328876683603011806781240875399082034264310566720890805091214424248774041923260626731688363284280491219898149436858993114712598579290882200906803651105733666087 : Int) * 44132183889653458778288469058487410876981642813257749041037165734072323779837000059196030434776119432006742104724844116368679091767798261478286006681600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) + ((q11EdgeS002G015082P07LogUp - q11EdgeS002G015082P07LogDown) / q11EdgeS002G015082P07LogDown)) + ((q11EdgeS002G015082P07LogK : Rat) * L2.hi)) = N3.frac (211892183328876683603011806781240875399082034264310566720890805091214424248774041923260626731688363284280491219898149436858993114712598579290882200906803651105733666087) (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540579161154 : Int) * 430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 ≤ (211892183328213618193710306884169277644947527524982827790870671926420042135276959557791452135654843800660131501967237618931546300603130618938756496128105659402879310553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279807124757825599896688336933453542118727957642009490178592934799227466560962438264127855963589883060847434422269913505603579857388748656070906257377670927401644720128 rfl
  have hInt115 : (211892183328213618193710306884169277644947527524982827790870671926420042135276959557791452135654843800660131501967237618931546300603130618938756496128105659402879310553 : Int) * 1099511627776 < ((540579161154 : Int)+1) * 430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151171233539571458485034993715837579726795897956210715300285636822572570351508265438958378751020658267343406444183642318309301898156156241177980526622329072598355279871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) + ((q11EdgeS002G015082P07LogK : Rat) * L2.lo))) = N3.frac (540579161154) 1099511627776 := root129_rdn_cert (540579161154 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540579161157 : Int)-1) * 430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 < (211892183328876683603011806781240875399082034264310566720890805091214424248774041923260626731688363284280491219898149436858993114712598579290882200906803651105733666087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146898535666083326120730577900408637436764593341570247696189325506943604219777724893917627028001483481342820326685187106944217286383302664570583396485205486041418432511 rfl
  have hInt119 : (211892183328876683603011806781240875399082034264310566720890805091214424248774041923260626731688363284280491219898149436858993114712598579290882200906803651105733666087 : Int) * 1099511627776 ≤ (540579161157 : Int) * 430978358297397058381723330649291121845523855598220205478878571621800036912470703703086234714610541328190840866453555823912881755544904897248886784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284079822631313732260992752748882484408759262256649957782689246114856432692692978809168607686609057846848020539768368716968664469161602232678303387514794513958581567488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) + ((q11EdgeS002G015082P07LogUp - q11EdgeS002G015082P07LogDown) / q11EdgeS002G015082P07LogDown)) + ((q11EdgeS002G015082P07LogK : Rat) * L2.hi))) = N3.frac (540579161157) 1099511627776 := root129_rup_cert (540579161157 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082P07LogPositive.lo = N3.frac (270289580577) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G015082P07LogPositive.hi = N3.frac (540579161157) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540579161154 : Int) * 549755813888 = (270289580577 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) + ((q11EdgeS002G015082P07LogK : Rat) * L2.lo))) = q11EdgeS002G015082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540579161157 : Int) * 1099511627776 = (540579161157 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082P07LogY * q11EdgeS002G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P07LogY) * q11EdgeS002G015082P07LogP6) / ((1 : Rat) - (q11EdgeS002G015082P07LogY ^ 2))))) + ((q11EdgeS002G015082P07LogUp - q11EdgeS002G015082P07LogDown) / q11EdgeS002G015082P07LogDown)) + ((q11EdgeS002G015082P07LogK : Rat) * L2.hi))) = q11EdgeS002G015082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082P07LogValue : QI := ⟨((270289580577 : Rat) / 549755813888), ((540579161157 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P07LogValue_exact : logI q11EdgeS002G015082P07LogArgument = q11EdgeS002G015082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P07LogArgument q11EdgeS002G015082P07LogK q11EdgeS002G015082P07LogPositive q11EdgeS002G015082P07LogValue q11EdgeS002G015082P07LogK_exact q11EdgeS002G015082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P07LogArgument = N3.frac (645575346460591473807921858283341336516569) (394842932368399171080358458903475406640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394842932368399171080358458903475406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394842932368399171080358458903475406640624 rfl
  have hInt7 : (0 : Int) * 394842932368399171080358458903475406640625 < (645575346460591473807921858283341336516569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645575346460591473807921858283341336516568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P07LogPositive.lo = N3.frac (270289580577) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G015082P07LogPositive.hi = N3.frac (540579161157) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082P07LogValue.lo = N3.frac (270289580577) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G015082P07LogValue.hi = N3.frac (540579161157) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (270289580577 : Int) * 549755813888 = (270289580577 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G015082P07LogPositive.lo = q11EdgeS002G015082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (540579161157 : Int) * 1099511627776 = (540579161157 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082P07LogPositive.hi = q11EdgeS002G015082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P07AtanMagnitude : Rat := ((796583587578399115163 : Rat) / 105023494806250000000)
def q11EdgeS002G015082P07AtanReduced : Rat := ((105023494806250000000 : Rat) / 796583587578399115163)
def q11EdgeS002G015082P07AtanRatio : Rat := ((-376489608353399115163 : Rat) / 3291357845119846460652)
def q11EdgeS002G015082P07AtanDown : Rat := ((-62885095089 : Rat) / 549755813888)
def q11EdgeS002G015082P07AtanUp : Rat := ((-125770190177 : Rat) / 1099511627776)
def q11EdgeS002G015082P07AtanIndex : Nat := 1
theorem q11EdgeS002G015082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P07AtanArgument = q11EdgeS002G015082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P07AtanArgument = N3.frac (796583587578399115163) (105023494806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (105023494806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105023494806249999999 rfl
  have hInt5 : (0 : Int) * 105023494806250000000 ≤ (796583587578399115163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796583587578399115163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P07AtanMagnitude = N3.frac (796583587578399115163) (105023494806250000000) := rfl
  have hInt8 : (105023494806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105023494806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (796583587578399115163 : Int) * 105023494806250000000 = (796583587578399115163 : Int) * 105023494806250000000 := rfl
  have hBridge11 : q11EdgeS002G015082P07AtanArgument = q11EdgeS002G015082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P07AtanMagnitude = q11EdgeS002G015082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P07AtanMagnitude = N3.frac (796583587578399115163) (105023494806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (105023494806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105023494806249999999 rfl
  have hInt5 : (1 : Int) * 105023494806250000000 < (796583587578399115163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691560092772149115162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (105023494806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 105023494806250000000 * (796583587578399115163 : Int) = (105023494806250000000 : Int) * 1 * (796583587578399115163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P07AtanMagnitude) = N3.frac (105023494806250000000) (796583587578399115163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P07AtanReduced = N3.frac (105023494806250000000) (796583587578399115163) := rfl
  have hInt14 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (105023494806250000000 : Int) * 796583587578399115163 = (105023494806250000000 : Int) * 796583587578399115163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P07AtanMagnitude) = q11EdgeS002G015082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P07AtanIndex_exact : atIdx q11EdgeS002G015082P07AtanReduced = q11EdgeS002G015082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P07AtanReduced = N3.frac (105023494806250000000) (796583587578399115163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (796583587578399115163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796583587578399115162 rfl
  have hInt12 : (1 : Int) * 796583587578399115163 ≤ (105023494806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43604370871600884837 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G015082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (796583587578399115163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796583587578399115162 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (105023494806250000000 : Int) * 8 < (3 : Int) * 796583587578399115163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549562804285197345488 rfl
  have hBridge25 : q11EdgeS002G015082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G015082P07AtanIndex]
theorem q11EdgeS002G015082P07AtanRatio_exact : (q11EdgeS002G015082P07AtanReduced - (q11EdgeS002G015082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P07AtanReduced * ((q11EdgeS002G015082P07AtanIndex : Rat) / 4)) = q11EdgeS002G015082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P07AtanReduced = N3.frac (105023494806250000000) (796583587578399115163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G015082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G015082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G015082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3186334350313596460652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((105023494806250000000 : Int) * 4 - (1 : Int) * 796583587578399115163) * (3186334350313596460652 : Int) = (-376489608353399115163 : Int) * 796583587578399115163 * 4 := rfl
  have hBridge16 : (q11EdgeS002G015082P07AtanReduced - ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-376489608353399115163) (3186334350313596460652) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105023494806250000000 : Int) * (1 : Int) * (796583587578399115163 : Int) = (26255873701562500000 : Int) * 796583587578399115163 * 4 := rfl
  have hBridge22 : (q11EdgeS002G015082P07AtanReduced * ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (26255873701562500000) (796583587578399115163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 796583587578399115163 + (26255873701562500000 : Int) * 1) * (796583587578399115163 : Int) = (822839461279961615163 : Int) * 1 * 796583587578399115163 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P07AtanReduced * ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (822839461279961615163) (796583587578399115163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3186334350313596460652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (796583587578399115163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3291357845119846460652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (822839461279961615163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-376489608353399115163 : Int) * 796583587578399115163 * (3291357845119846460652 : Int) = (-376489608353399115163 : Int) * 3186334350313596460652 * (822839461279961615163 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P07AtanReduced - ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P07AtanReduced * ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-376489608353399115163) (3291357845119846460652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P07AtanRatio = N3.frac (-376489608353399115163) (3291357845119846460652) := rfl
  have hInt35 : (3291357845119846460652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3291357845119846460652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-376489608353399115163 : Int) * 3291357845119846460652 = (-376489608353399115163 : Int) * 3291357845119846460652 := rfl
  have hBridge38 : ((q11EdgeS002G015082P07AtanReduced - ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P07AtanReduced * ((q11EdgeS002G015082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P07AtanDown_exact : rdn q11EdgeS002G015082P07AtanRatio = q11EdgeS002G015082P07AtanDown := by
  have hBridge1 : q11EdgeS002G015082P07AtanRatio = N3.frac (-376489608353399115163) (3291357845119846460652) := rfl
  have hInt2 : 0 < (3291357845119846460652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-125770190178 : Int) * 3291357845119846460652 ≤ (-376489608353399115163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3180770382894020308568 rfl
  have hInt4 : (-376489608353399115163 : Int) * 1099511627776 < ((-125770190178 : Int)+1) * 3291357845119846460652 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110587462225826152083 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P07AtanRatio) = N3.frac (-125770190178) 1099511627776 := root129_rdn_cert (-125770190178 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125770190178 : Int) * 549755813888 = (-62885095089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P07AtanRatio) = q11EdgeS002G015082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P07AtanUp_exact : rup q11EdgeS002G015082P07AtanRatio = q11EdgeS002G015082P07AtanUp := by
  have hBridge1 : q11EdgeS002G015082P07AtanRatio = N3.frac (-376489608353399115163) (3291357845119846460652) := rfl
  have hInt2 : 0 < (3291357845119846460652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-125770190177 : Int)-1) * 3291357845119846460652 < (-376489608353399115163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3180770382894020308567 rfl
  have hInt4 : (-376489608353399115163 : Int) * 1099511627776 ≤ (-125770190177 : Int) * 3291357845119846460652 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110587462225826152084 rfl
  have hBridge5 : (rup q11EdgeS002G015082P07AtanRatio) = N3.frac (-125770190177) 1099511627776 := root129_rup_cert (-125770190177 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P07AtanUp = N3.frac (-125770190177) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125770190177 : Int) * 1099511627776 = (-125770190177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P07AtanRatio) = q11EdgeS002G015082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P07AtanH0 : Rat := ((966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G015082P07AtanH1 : Rat := ((3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G015082P07AtanH2 : Rat := ((2106070658965846330892667476040314452812927436513231703628570934950502013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G015082P07AtanH3 : Rat := ((994666373103325434110210584788318436272335607111 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G015082P07AtanH4 : Rat := ((3288955187281057083180695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G015082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P07AtanP1 : Rat := ((3954535184352571917921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G015082P07AtanP2 : Rat := ((15638348524282429964742216222234492360962241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G015082P07AtanP3 : Rat := ((61842399464442990180912269913913386721633704265891624738432220961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G015082P07AtanP4 : Rat := ((244557944566926455020599384883923548688288965798842290814516144266696649926883427742081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G015082P07AtanP5 : Rat := ((967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G015082P07AtanP6 : Rat := ((3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G015082P07AtanH6_exact : hsum (-q11EdgeS002G015082P07AtanDown ^ 2) 6 0 = q11EdgeS002G015082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge8 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (-3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P07AtanH5_exact : hsum (-q11EdgeS002G015082P07AtanDown ^ 2) 5 1 = q11EdgeS002G015082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge8 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (-3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3954535184352571917921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH6)) = q11EdgeS002G015082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P07AtanDown ^ 2) 5 0 q11EdgeS002G015082P07AtanH6 q11EdgeS002G015082P07AtanH5 q11EdgeS002G015082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c3bc4ac2cd638d63 : q11EdgeS002G015082P07AtanH4 = N3.frac (3288955187281057083180695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanH4_exact : hsum (-q11EdgeS002G015082P07AtanDown ^ 2) 4 2 = q11EdgeS002G015082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge8 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (-3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P07AtanH4 = N3.frac (3288955187281057083180695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c3bc4ac2cd638d63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3954535184352571917921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3954535184352571917921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH5) = N3.frac (-3954535184352571917921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3954535184352571917921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288955187281057083180695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH5)) = N3.frac (3288955187281057083180695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288955187281057083180695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288955187281057083180695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH5)) = q11EdgeS002G015082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P07AtanDown ^ 2) 4 1 q11EdgeS002G015082P07AtanH5 q11EdgeS002G015082P07AtanH4 q11EdgeS002G015082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bca994601ff72230 : q11EdgeS002G015082P07AtanH3 = N3.frac (994666373103325434110210584788318436272335607111) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanH3_exact : hsum (-q11EdgeS002G015082P07AtanDown ^ 2) 3 3 = q11EdgeS002G015082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge8 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (-3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P07AtanH3 = N3.frac (994666373103325434110210584788318436272335607111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bca994601ff72230
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P07AtanH4 = N3.frac (3288955187281057083180695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c3bc4ac2cd638d63
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3954535184352571917921 : Int) * (3288955187281057083180695 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1445143223095760307831819672018019963016859455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH4) = N3.frac (-1445143223095760307831819672018019963016859455) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1445143223095760307831819672018019963016859455 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994666373103325434110210584788318436272335607111 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH4)) = N3.frac (994666373103325434110210584788318436272335607111) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994666373103325434110210584788318436272335607111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994666373103325434110210584788318436272335607111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH4)) = q11EdgeS002G015082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P07AtanDown ^ 2) 3 2 q11EdgeS002G015082P07AtanH4 q11EdgeS002G015082P07AtanH3 q11EdgeS002G015082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7cb031fe3a64856 : q11EdgeS002G015082P07AtanH2 = N3.frac (2106070658965846330892667476040314452812927436513231703628570934950502013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanH2_exact : hsum (-q11EdgeS002G015082P07AtanDown ^ 2) 2 4 = q11EdgeS002G015082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge8 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (-3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P07AtanH2 = N3.frac (2106070658965846330892667476040314452812927436513231703628570934950502013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b7cb031fe3a64856
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P07AtanH3 = N3.frac (994666373103325434110210584788318436272335607111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bca994601ff72230
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3954535184352571917921 : Int) * (994666373103325434110210584788318436272335607111 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3933443169129463127447465908201877308402825383049471072297305195936231 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH3) = N3.frac (-3933443169129463127447465908201877308402825383049471072297305195936231) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3933443169129463127447465908201877308402825383049471072297305195936231 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106070658965846330892667476040314452812927436513231703628570934950502013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH3)) = N3.frac (2106070658965846330892667476040314452812927436513231703628570934950502013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106070658965846330892667476040314452812927436513231703628570934950502013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106070658965846330892667476040314452812927436513231703628570934950502013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH3)) = q11EdgeS002G015082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P07AtanDown ^ 2) 2 3 q11EdgeS002G015082P07AtanH3 q11EdgeS002G015082P07AtanH2 q11EdgeS002G015082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69ebf6cf774dd2e5 : q11EdgeS002G015082P07AtanH1 = N3.frac (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanH1_exact : hsum (-q11EdgeS002G015082P07AtanDown ^ 2) 1 5 = q11EdgeS002G015082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge8 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (-3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P07AtanH1 = N3.frac (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69ebf6cf774dd2e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P07AtanH2 = N3.frac (2106070658965846330892667476040314452812927436513231703628570934950502013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b7cb031fe3a64856
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3954535184352571917921 : Int) * (2106070658965846330892667476040314452812927436513231703628570934950502013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8328530521613045741361092416931689070095661299074690533257516296543723018419220017925181274973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH2) = N3.frac (-8328530521613045741361092416931689070095661299074690533257516296543723018419220017925181274973) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8328530521613045741361092416931689070095661299074690533257516296543723018419220017925181274973 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH2)) = N3.frac (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH2)) = q11EdgeS002G015082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P07AtanDown ^ 2) 1 4 q11EdgeS002G015082P07AtanH2 q11EdgeS002G015082P07AtanH1 q11EdgeS002G015082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_240cad6973684c7a : q11EdgeS002G015082P07AtanH0 = N3.frac (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanH0_exact : hsum (-q11EdgeS002G015082P07AtanDown ^ 2) 0 6 = q11EdgeS002G015082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge8 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (-3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P07AtanH0 = N3.frac (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_240cad6973684c7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P07AtanH1 = N3.frac (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69ebf6cf774dd2e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3954535184352571917921 : Int) * (3187338661675592041377804835543257917641436614178210758203395494124253965419533792129194782232041 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4201480960681122408889876628127627810509316607019059219108402792696451435860314469574365893471494841739826876209435587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH1) = N3.frac (-4201480960681122408889876628127627810509316607019059219108402792696451435860314469574365893471494841739826876209435587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4201480960681122408889876628127627810509316607019059219108402792696451435860314469574365893471494841739826876209435587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH1)) = N3.frac (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P07AtanDown ^ 2)) * q11EdgeS002G015082P07AtanH1)) = q11EdgeS002G015082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P07AtanDown ^ 2) 0 5 q11EdgeS002G015082P07AtanH1 q11EdgeS002G015082P07AtanH0 q11EdgeS002G015082P07AtanH1_exact hBridge33
theorem q11EdgeS002G015082P07AtanP0_exact : (q11EdgeS002G015082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9a5cd32c13c0638 : q11EdgeS002G015082P07AtanP1 = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanP1_exact : (q11EdgeS002G015082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P07AtanP1 = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9a5cd32c13c0638
  have hBridge2 : q11EdgeS002G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge10 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3954535184352571917921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07AtanP0 * (q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3954535184352571917921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3954535184352571917921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P07AtanP0 * (q11EdgeS002G015082P07AtanDown ^ 2)) = q11EdgeS002G015082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07AtanDown ^ 2) 0 q11EdgeS002G015082P07AtanP0 q11EdgeS002G015082P07AtanP1 q11EdgeS002G015082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5aeb98b94aa7dc3e : q11EdgeS002G015082P07AtanP2 = N3.frac (15638348524282429964742216222234492360962241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanP2_exact : (q11EdgeS002G015082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P07AtanP2 = N3.frac (15638348524282429964742216222234492360962241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5aeb98b94aa7dc3e
  have hBridge2 : q11EdgeS002G015082P07AtanP1 = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9a5cd32c13c0638
  have hBridge3 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge10 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3954535184352571917921 : Int) * (3954535184352571917921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15638348524282429964742216222234492360962241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07AtanP1 * (q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (15638348524282429964742216222234492360962241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15638348524282429964742216222234492360962241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15638348524282429964742216222234492360962241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P07AtanP1 * (q11EdgeS002G015082P07AtanDown ^ 2)) = q11EdgeS002G015082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07AtanDown ^ 2) 1 q11EdgeS002G015082P07AtanP1 q11EdgeS002G015082P07AtanP2 q11EdgeS002G015082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_58585ff27aeff227 : q11EdgeS002G015082P07AtanP3 = N3.frac (61842399464442990180912269913913386721633704265891624738432220961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanP3_exact : (q11EdgeS002G015082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P07AtanP3 = N3.frac (61842399464442990180912269913913386721633704265891624738432220961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_58585ff27aeff227
  have hBridge2 : q11EdgeS002G015082P07AtanP2 = N3.frac (15638348524282429964742216222234492360962241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5aeb98b94aa7dc3e
  have hBridge3 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge10 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15638348524282429964742216222234492360962241 : Int) * (3954535184352571917921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (61842399464442990180912269913913386721633704265891624738432220961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07AtanP2 * (q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (61842399464442990180912269913913386721633704265891624738432220961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61842399464442990180912269913913386721633704265891624738432220961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (61842399464442990180912269913913386721633704265891624738432220961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P07AtanP2 * (q11EdgeS002G015082P07AtanDown ^ 2)) = q11EdgeS002G015082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07AtanDown ^ 2) 2 q11EdgeS002G015082P07AtanP2 q11EdgeS002G015082P07AtanP3 q11EdgeS002G015082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a556d1497cf9c1b : q11EdgeS002G015082P07AtanP4 = N3.frac (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanP4_exact : (q11EdgeS002G015082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P07AtanP4 = N3.frac (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a556d1497cf9c1b
  have hBridge2 : q11EdgeS002G015082P07AtanP3 = N3.frac (61842399464442990180912269913913386721633704265891624738432220961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_58585ff27aeff227
  have hBridge3 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge10 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61842399464442990180912269913913386721633704265891624738432220961 : Int) * (3954535184352571917921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07AtanP3 * (q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P07AtanP3 * (q11EdgeS002G015082P07AtanDown ^ 2)) = q11EdgeS002G015082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07AtanDown ^ 2) 3 q11EdgeS002G015082P07AtanP3 q11EdgeS002G015082P07AtanP4 q11EdgeS002G015082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d53c841782b6e11 : q11EdgeS002G015082P07AtanP5 = N3.frac (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanP5_exact : (q11EdgeS002G015082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P07AtanP5 = N3.frac (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8d53c841782b6e11
  have hBridge2 : q11EdgeS002G015082P07AtanP4 = N3.frac (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a556d1497cf9c1b
  have hBridge3 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge10 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244557944566926455020599384883923548688288965798842290814516144266696649926883427742081 : Int) * (3954535184352571917921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07AtanP4 * (q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P07AtanP4 * (q11EdgeS002G015082P07AtanDown ^ 2)) = q11EdgeS002G015082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07AtanDown ^ 2) 4 q11EdgeS002G015082P07AtanP4 q11EdgeS002G015082P07AtanP5 q11EdgeS002G015082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_77d07b56d8ba9490 : q11EdgeS002G015082P07AtanP6 = N3.frac (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanP6_exact : (q11EdgeS002G015082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P07AtanP6 = N3.frac (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_77d07b56d8ba9490
  have hBridge2 : q11EdgeS002G015082P07AtanP5 = N3.frac (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8d53c841782b6e11
  have hBridge3 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62885095089 : Int) * (-62885095089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3954535184352571917921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P07AtanDown ^ 2) = (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanDown) := pow_two q11EdgeS002G015082P07AtanDown
  have hBridge10 : (q11EdgeS002G015082P07AtanDown ^ 2) = N3.frac (3954535184352571917921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (967112996402856572678132574282999693945493545531060969956723510792550979842518708464407806415120116689733601 : Int) * (3954535184352571917921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P07AtanP5 * (q11EdgeS002G015082P07AtanDown ^ 2)) = N3.frac (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P07AtanP5 * (q11EdgeS002G015082P07AtanDown ^ 2)) = q11EdgeS002G015082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P07AtanDown ^ 2) 5 q11EdgeS002G015082P07AtanP5 q11EdgeS002G015082P07AtanP6 q11EdgeS002G015082P07AtanP5_exact hBridge19
def q11EdgeS002G015082P07AtanSeries : QI := ⟨((-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489 : Rat) / (5005 * 2 ^ 507)), ((-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G015082P07AtanShifted : QI := ⟨((26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783 : Rat) / (477313995361328125 * 2 ^ 507)), ((26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G015082P07AtanPositive : QI := ⟨((287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159 : Rat) / (477313995361328125 * 2 ^ 507)), ((287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G015082P07AtanValue : QI := ⟨((395744462329 : Rat) / 274877906944), ((791488924659 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1450be2e34c6bad7 : q11EdgeS002G015082P07AtanSeries.lo = N3.frac (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e24aa03521b8d546 : q11EdgeS002G015082P07AtanSeries.hi = N3.frac (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanSeries_exact : atser q11EdgeS002G015082P07AtanRatio = q11EdgeS002G015082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P07AtanRatio q11EdgeS002G015082P07AtanDown q11EdgeS002G015082P07AtanUp q11EdgeS002G015082P07AtanH0 q11EdgeS002G015082P07AtanP6 q11EdgeS002G015082P07AtanSeries
    q11EdgeS002G015082P07AtanDown_exact q11EdgeS002G015082P07AtanUp_exact q11EdgeS002G015082P07AtanH0_exact q11EdgeS002G015082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P07AtanDown = N3.frac (-62885095089) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082P07AtanUp = N3.frac (-125770190177) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P07AtanH0 = N3.frac (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_240cad6973684c7a
  have hBridge7 : q11EdgeS002G015082P07AtanP6 = N3.frac (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_77d07b56d8ba9490
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-62885095089 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62885095088 rfl
  have hBridge11 : q11EdgeS002G015082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-62885095089 : Int) * (966663951718478845381665671439411016346655459017249546679137546687918133013830954995673154626892826547735486804950510653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-60788754522925047150260974245674393265113561927420680234159708795979908802022109757074585912276755714066329685349017658353012483117 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanH0) = N3.frac (-60788754522925047150260974245674393265113561927420680234159708795979908802022109757074585912276755714066329685349017658353012483117) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G015082P07AtanDown) = N3.frac (62885095089) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-62885095089) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (62885095089 : Int) * (3824482371519738638749408688210825791900348207566905241525842585444775143470157253523983913779473528109000523776406281395127763521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (240502937599222989738183985400660533202867123045055545442805122436540292255344456321638808760128570191492812294430114380229500990321990448369 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G015082P07AtanDown) * q11EdgeS002G015082P07AtanP6) = N3.frac (240502937599222989738183985400660533202867123045055545442805122436540292255344456321638808760128570191492812294430114380229500990321990448369) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (240502937599222989738183985400660533202867123045055545442805122436540292255344456321638808760128570191492812294430114380229500990321990448369 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (240502937599222989738183985400660533202867123045055545442805122436540292255344456321638808760128570191492812294430114380229500990321990448369 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G015082P07AtanDown) * q11EdgeS002G015082P07AtanP6) / (13 : Rat)) = N3.frac (240502937599222989738183985400660533202867123045055545442805122436540292255344456321638808760128570191492812294430114380229500990321990448369) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-60788754522925047150260974245674393265113561927420680234159708795979908802022109757074585912276755714066329685349017658353012483117 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (240502937599222989738183985400660533202867123045055545442805122436540292255344456321638808760128570191492812294430114380229500990321990448369 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanH0) - (((-q11EdgeS002G015082P07AtanDown) * q11EdgeS002G015082P07AtanP6) / (13 : Rat))) = N3.frac (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-60788754522925047150260974245674393265113561927420680234159708795979908802022109757074585912276755714066329685349017658353012483117 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (240502937599222989738183985400660533202867123045055545442805122436540292255344456321638808760128570191492812294430114380229500990321990448369 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-238839558376091297877174280548978216582695773135142389235496306136312732015731872899013650558783337011838149881480174632320063214663652069692185729243177359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanH0) + (((-q11EdgeS002G015082P07AtanDown) * q11EdgeS002G015082P07AtanP6) / (13 : Rat))) = N3.frac (-238839558376091297877174280548978216582695773135142389235496306136312732015731872899013650558783337011838149881480174632320063214663652069692185729243177359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-125770190177 : Int) * 549755813888 - (-62885095089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G015082P07AtanUp - q11EdgeS002G015082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-238839558376091297877174280548978216582695773135142389235496306136312732015731872899013650558783337011838149881480174632320063214663652069692185729243177359 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanH0) + (((-q11EdgeS002G015082P07AtanDown) * q11EdgeS002G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P07AtanUp - q11EdgeS002G015082P07AtanDown)) = N3.frac (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G015082P07AtanSeries.lo = N3.frac (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1450be2e34c6bad7
  have hBridge53 : q11EdgeS002G015082P07AtanSeries.hi = N3.frac (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e24aa03521b8d546
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanH0) - (((-q11EdgeS002G015082P07AtanDown) * q11EdgeS002G015082P07AtanP6) / (13 : Rat))) = q11EdgeS002G015082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G015082P07AtanDown * q11EdgeS002G015082P07AtanH0) + (((-q11EdgeS002G015082P07AtanDown) * q11EdgeS002G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P07AtanUp - q11EdgeS002G015082P07AtanDown)) = q11EdgeS002G015082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_19eba272f9a4fc2f : q11EdgeS002G015082P07AtanShifted.lo = N3.frac (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8e2deacec3e3f9a : q11EdgeS002G015082P07AtanShifted.hi = N3.frac (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanShifted_exact : atanS q11EdgeS002G015082P07AtanReduced = q11EdgeS002G015082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P07AtanReduced q11EdgeS002G015082P07AtanRatio q11EdgeS002G015082P07AtanIndex q11EdgeS002G015082P07AtanSeries q11EdgeS002G015082P07AtanShifted
    q11EdgeS002G015082P07AtanIndex_exact q11EdgeS002G015082P07AtanRatio_exact q11EdgeS002G015082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G015082P07AtanSeries.lo = N3.frac (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1450be2e34c6bad7
  have hBridge9 : q11EdgeS002G015082P07AtanSeries.hi = N3.frac (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e24aa03521b8d546
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-238839558376276485139125682251076618251454281745708596920240998906303691960008008924050265790150998894583448880527624097786774402736428785454733661888421489 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G015082P07AtanSeries.lo) = N3.frac (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-238839558374184028407651387346089435560342892597999843617327582917312478038324037748526232720807002533587078431815265722375893274772085038652776809814712719 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G015082P07AtanSeries.hi) = N3.frac (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G015082P07AtanShifted.lo = N3.frac (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19eba272f9a4fc2f
  have hBridge21 : q11EdgeS002G015082P07AtanShifted.hi = N3.frac (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e2deacec3e3f9a
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G015082P07AtanSeries.lo) = q11EdgeS002G015082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G015082P07AtanSeries.hi) = q11EdgeS002G015082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G015082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_05f14664bc755bb8 : q11EdgeS002G015082P07AtanPositive.lo = N3.frac (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e37f43bae5bed016 : q11EdgeS002G015082P07AtanPositive.hi = N3.frac (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P07AtanPositive_exact : atanP q11EdgeS002G015082P07AtanMagnitude = q11EdgeS002G015082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P07AtanMagnitude q11EdgeS002G015082P07AtanReduced q11EdgeS002G015082P07AtanShifted q11EdgeS002G015082P07AtanPositive
    q11EdgeS002G015082P07AtanReduced_exact q11EdgeS002G015082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P07AtanMagnitude = N3.frac (796583587578399115163) (105023494806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (105023494806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105023494806249999999 rfl
  have hInt7 : (1 : Int) * 105023494806250000000 < (796583587578399115163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691560092772149115162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P07AtanShifted.lo = N3.frac (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19eba272f9a4fc2f
  have hBridge24 : q11EdgeS002G015082P07AtanShifted.hi = N3.frac (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e2deacec3e3f9a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (26216183832384148837157070695272041894878988889297959319984422689337292891808643548948473356478424887365972971648441066485423339720669153173119766755296129958115749382561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P07AtanShifted.hi) = N3.frac (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (26216183832184596612457246855791417567570153970087523496098928923530591996961429542559022579424460484721128272493807272284033147822008120059197004977340044141601850930783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P07AtanShifted.lo) = N3.frac (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P07AtanPositive.lo = N3.frac (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f14664bc755bb8
  have hBridge46 : q11EdgeS002G015082P07AtanPositive.hi = N3.frac (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e37f43bae5bed016
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P07AtanShifted.hi) = q11EdgeS002G015082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P07AtanShifted.lo) = q11EdgeS002G015082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P07AtanValue_exact : atanI q11EdgeS002G015082P07AtanArgument = q11EdgeS002G015082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P07AtanArgument q11EdgeS002G015082P07AtanMagnitude q11EdgeS002G015082P07AtanPositive q11EdgeS002G015082P07AtanValue
    q11EdgeS002G015082P07AtanMagnitude_exact q11EdgeS002G015082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P07AtanArgument = N3.frac (796583587578399115163) (105023494806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (105023494806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105023494806249999999 rfl
  have hInt7 : (0 : Int) * 105023494806250000000 ≤ (796583587578399115163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796583587578399115163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P07AtanPositive.lo = N3.frac (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f14664bc755bb8
  have hBridge10 : q11EdgeS002G015082P07AtanPositive.hi = N3.frac (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e37f43bae5bed016
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1582977849316 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73786421475802240789438073550164157517928993309409594887065152498712633885188696677348672205179593906171768156672837337311372952001414444366946510909572440225656428560384 rfl
  have hInt13 : (287930042546474587734741917855419668946720306004526999418727902704985313908656602390295856446308675691609135887914453551708874830034811741562988251617844931015800805144159 : Int) * 1099511627776 < ((1582977849316 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126205277651641485521792571379305248693549198102279116921575878962727181190560768010038617981479955734211384358688956551862606161916510265495227324354427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P07AtanPositive.lo) = N3.frac (1582977849316) 1099511627776 := root129_rdn_cert (1582977849316 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1582977849318 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93204714853849930452517269104278074774462484982316552225001746067706169416487316716162445472461871096363591362024340537214768615260001183757362139028171359772639003410431 rfl
  have hInt17 : (287930042546674139960441700190537511905585294148384782273670787427850458362547021553992506298741387417690917038002385094112180784510281744122780908965390640381625572772257 : Int) * 1099511627776 ≤ (1582977849318 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106786984273593795858713375825191331437015706429372159583639285393733645659262147971224844714197678544019561153337453351959210498657923526104811696235828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G015082P07AtanPositive.hi) = N3.frac (1582977849318) 1099511627776 := root129_rup_cert (1582977849318 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P07AtanValue.lo = N3.frac (395744462329) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G015082P07AtanValue.hi = N3.frac (791488924659) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582977849316 : Int) * 274877906944 = (395744462329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P07AtanPositive.lo) = q11EdgeS002G015082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582977849318 : Int) * 549755813888 = (791488924659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P07AtanPositive.hi) = q11EdgeS002G015082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P07 : EV := ⟨⟨((-393318041679 : Rat) / 549755813888), ((-786636083355 : Rat) / 1099511627776)⟩, ⟨((270289580577 : Rat) / 1099511627776), ((540579161157 : Rat) / 2199023255552)⟩, ⟨((395744462329 : Rat) / 274877906944), ((791488924659 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G015082P07AtU_exact : edge q11EdgeS002G015082P07U q11EdgeS002G015082Y = q11EdgeS002G015082P07 := by
  refine q11Edge082_exact q11EdgeS002G015082P07U q11EdgeS002G015082Y q11EdgeS002G015082P07LogArgument q11EdgeS002G015082P07AtanArgument q11EdgeS002G015082P07LogValue q11EdgeS002G015082P07AtanValue q11EdgeS002G015082P07
    q11EdgeS002G015082P07LogArgument_exact q11EdgeS002G015082P07AtanArgument_exact q11EdgeS002G015082P07LogValue_exact q11EdgeS002G015082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P07U = N3.frac (796583587578399115163) (628365285776035825625) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (628365285776035825625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628365285776035825624 rfl
  have hInt18 : (0 : Int) * 628365285776035825625 ≤ (796583587578399115163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796583587578399115163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P07LogValue.lo = N3.frac (270289580577) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G015082P07LogValue.hi = N3.frac (540579161157) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (270289580577 : Int) * (1099511627776 : Int) = (270289580577 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.lo) = N3.frac (270289580577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (540579161157 : Int) * (2199023255552 : Int) = (540579161157 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.hi) = N3.frac (540579161157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P07AtanValue.lo = N3.frac (395744462329) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G015082P07AtanValue.hi = N3.frac (791488924659) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((270289580577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829222047199 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.lo) - (1 : Rat)) = N3.frac (-829222047199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690894938201540570005435842560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (796583587578399115163 : Int) * (-829222047199 : Int) * (690894938201540570005435842560000 : Int) = (-660544673256884021186553022578437 : Int) * 628365285776035825625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.lo) - (1 : Rat))) = N3.frac (-660544673256884021186553022578437) (690894938201540570005435842560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (395744462329 : Int) * (2159046681879814281266987008 : Int) = (519530831050149128484453125 : Int) * 1005384457241657321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.lo) = N3.frac (519530831050149128484453125) (2159046681879814281266987008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690894938201540570005435842560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690894938201540570005435842560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-660544673256884021186553022578437 : Int) * 2159046681879814281266987008 + (519530831050149128484453125 : Int) * 690894938201540570005435842560000) * (690894938201540570005435842560000 : Int) = (-494294807320836300071528022578437 : Int) * 690894938201540570005435842560000 * 2159046681879814281266987008 := rfl
  have hBridge57 : ((q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.lo)) = N3.frac (-494294807320836300071528022578437) (690894938201540570005435842560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((540579161157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658444094395 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1658444094395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628365285776035825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (276357975280616228002174337024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (796583587578399115163 : Int) * (-1658444094395 : Int) * (276357975280616228002174337024000 : Int) = (-264217869302275658322074169562277 : Int) * 628365285776035825625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.hi) - (1 : Rat))) = N3.frac (-264217869302275658322074169562277) (276357975280616228002174337024000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (791488924659 : Int) * (4318093363759628562533974016 : Int) = (1039061662101611050653984375 : Int) * 1005384457241657321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.hi) = N3.frac (1039061662101611050653984375) (4318093363759628562533974016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (276357975280616228002174337024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (276357975280616228002174337024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-264217869302275658322074169562277 : Int) * 4318093363759628562533974016 + (1039061662101611050653984375 : Int) * 276357975280616228002174337024000) * (276357975280616228002174337024000 : Int) = (-197717922927772551080219169562277 : Int) * 276357975280616228002174337024000 * 4318093363759628562533974016 := rfl
  have hBridge77 : ((q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.hi)) = N3.frac (-197717922927772551080219169562277) (276357975280616228002174337024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690894938201540570005435842560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-786636083358 : Int) * 690894938201540570005435842560000 ≤ (-494294807320836300071528022578437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170324657539902624333377608613888 rfl
  have hInt80 : (-494294807320836300071528022578437 : Int) * 1099511627776 < ((-786636083358 : Int)+1) * 690894938201540570005435842560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520570280661637945672058233946111 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.lo))) = N3.frac (-786636083358) 1099511627776 := root129_rdn_cert (-786636083358 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (276357975280616228002174337024000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-786636083355 : Int)-1) * 276357975280616228002174337024000 < (-197717922927772551080219169562277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133305305660826848197163297538047 rfl
  have hInt84 : (-197717922927772551080219169562277 : Int) * 1099511627776 ≤ (-786636083355 : Int) * 276357975280616228002174337024000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143052669619789379805011039485952 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.hi))) = N3.frac (-786636083355) 1099511627776 := root129_rup_cert (-786636083355 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P07.g.lo = N3.frac (-393318041679) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-786636083358 : Int) * 549755813888 = (-393318041679 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.lo))) = q11EdgeS002G015082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P07.g.hi = N3.frac (-786636083355) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-786636083355 : Int) * 1099511627776 = (-786636083355 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P07AtanValue.hi))) = q11EdgeS002G015082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P07.l.lo = N3.frac (270289580577) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270289580577 : Int) * 1099511627776 = (270289580577 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.lo) = q11EdgeS002G015082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P07.l.hi = N3.frac (540579161157) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (540579161157 : Int) * 2199023255552 = (540579161157 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P07LogValue.hi) = q11EdgeS002G015082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P07.a.lo = N3.frac (395744462329) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (395744462329 : Int) * 274877906944 = (395744462329 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G015082P07AtanValue.lo = q11EdgeS002G015082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P07.a.hi = N3.frac (791488924659) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791488924659 : Int) * 549755813888 = (791488924659 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G015082P07AtanValue.hi = q11EdgeS002G015082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P07_exact : edge (q11EdgeS002G015082X - pinnedEdge 7) q11EdgeS002G015082Y = q11EdgeS002G015082P07 := by
  rw [q11EdgeS002G015082P07U_exact]
  exact q11EdgeS002G015082P07AtU_exact

end Li2Lean.P0.Q11Data
end
