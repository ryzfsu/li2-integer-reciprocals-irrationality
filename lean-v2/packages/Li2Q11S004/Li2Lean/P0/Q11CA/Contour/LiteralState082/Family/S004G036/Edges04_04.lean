/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082P04U : Rat := ((12625733900813093 : Rat) / 13059213144222500)
def q11EdgeS004G036082P04LogArgument : Rat := ((335573638869775767333566520226649 : Rat) / 170543047946233714585129506250000)
def q11EdgeS004G036082P04AtanArgument : Rat := ((12625733900813093 : Rat) / 13272696875000000)
theorem q11EdgeS004G036082P04U_exact : q11EdgeS004G036082X - pinnedEdge 4 = q11EdgeS004G036082P04U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (24 : Int) * 3264803286055625) * (13059213144222500 : Int) = (12625733900813093 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 4) = N3.frac (12625733900813093) (13059213144222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P04U = N3.frac (12625733900813093) (13059213144222500) := rfl
  have hInt9 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12625733900813093 : Int) * 13059213144222500 = (12625733900813093 : Int) * 13059213144222500 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 4) = q11EdgeS004G036082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P04LogArgument_exact : q11EdgeS004G036082P04U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P04LogArgument := by
  have hBridge1 : q11EdgeS004G036082P04U = N3.frac (12625733900813093) (13059213144222500) := rfl
  have hInt2 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12625733900813093 : Int) * (12625733900813093 : Int) * (170543047946233714585129506250000 : Int) = (159409156534141001708566520226649 : Int) * 13059213144222500 * 13059213144222500 := rfl
  have hBridge6 : (q11EdgeS004G036082P04U * q11EdgeS004G036082P04U) = N3.frac (159409156534141001708566520226649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04U ^ 2) = (q11EdgeS004G036082P04U * q11EdgeS004G036082P04U) := pow_two q11EdgeS004G036082P04U
  have hBridge8 : (q11EdgeS004G036082P04U ^ 2) = N3.frac (159409156534141001708566520226649) (170543047946233714585129506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((159409156534141001708566520226649 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 170543047946233714585129506250000) * (170543047946233714585129506250000 : Int) = (335573638869775767333566520226649 : Int) * 170543047946233714585129506250000 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P04U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (335573638869775767333566520226649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P04LogArgument = N3.frac (335573638869775767333566520226649) (170543047946233714585129506250000) := rfl
  have hInt23 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335573638869775767333566520226649 : Int) * 170543047946233714585129506250000 = (335573638869775767333566520226649 : Int) * 170543047946233714585129506250000 := rfl
  have hBridge26 : ((q11EdgeS004G036082P04U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P04AtanArgument_exact : q11EdgeS004G036082P04U / q11EdgeS004G036082Y = q11EdgeS004G036082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P04U = N3.frac (12625733900813093) (13059213144222500) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12625733900813093 : Int) * 5223685257689 * (13272696875000000 : Int) = (12625733900813093 : Int) * 13059213144222500 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P04U / q11EdgeS004G036082Y) = N3.frac (12625733900813093) (13272696875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P04AtanArgument = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hInt10 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12625733900813093 : Int) * 13272696875000000 = (12625733900813093 : Int) * 13272696875000000 := rfl
  have hBridge13 : (q11EdgeS004G036082P04U / q11EdgeS004G036082Y) = q11EdgeS004G036082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P04LogK : Int := 1
def q11EdgeS004G036082P04LogDown : Rat := ((540870944837 : Rat) / 549755813888)
def q11EdgeS004G036082P04LogUp : Rat := ((1081741889675 : Rat) / 1099511627776)
def q11EdgeS004G036082P04LogY : Rat := ((-8884869051 : Rat) / 1090626758725)
theorem q11EdgeS004G036082P04LogK_exact : logRed q11EdgeS004G036082P04LogArgument = q11EdgeS004G036082P04LogK := by
  have hBridge1 : q11EdgeS004G036082P04LogArgument = N3.frac (335573638869775767333566520226649) (170543047946233714585129506250000) := rfl
  have hInt2 : (170543047946233714585129506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-82477485464100518894940751324151 : Int) * 335573638869775767333566520226649 + (162289054026657992702527203184382 : Int) * 170543047946233714585129506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P04LogArgument.num = (335573638869775767333566520226649 : Int) ∧ q11EdgeS004G036082P04LogArgument.den = (170543047946233714585129506250000 : Nat) := N3.canonical hInt2 (-82477485464100518894940751324151) (162289054026657992702527203184382) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 335573638869775767333566520226649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (335573638869775767333566520226649 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 335573638869775767333566520226649 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 107 ≤ 170543047946233714585129506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (170543047946233714585129506250000 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 170543047946233714585129506250000 = 107 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341086095892467429170259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335573638869775767333566520226649 : Int) * 1 * (341086095892467429170259012500000 : Int) = (335573638869775767333566520226649 : Int) * 170543047946233714585129506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P04LogArgument / pow2z (1 : Int)) = N3.frac (335573638869775767333566520226649) (341086095892467429170259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (341086095892467429170259012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341086095892467429170259012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (335573638869775767333566520226649 : Int) * 3 ≤ (4 : Int) * 341086095892467429170259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357623466960542414680336489320053 rfl
  have hBridge42 : (q11EdgeS004G036082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (341086095892467429170259012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341086095892467429170259012499999 rfl
  have hInt45 : (2 : Int) * 341086095892467429170259012500000 ≤ (335573638869775767333566520226649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324548724824392443660181535679947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 107 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 335573638869775767333566520226649 : Int) - (Nat.log2 170543047946233714585129506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G036082P04LogDown_exact : rdn (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK) = q11EdgeS004G036082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogArgument = N3.frac (335573638869775767333566520226649) (170543047946233714585129506250000) := rfl
  have hInt10 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341086095892467429170259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (335573638869775767333566520226649 : Int) * 1 * (341086095892467429170259012500000 : Int) = (335573638869775767333566520226649 : Int) * 170543047946233714585129506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK) = N3.frac (335573638869775767333566520226649) (341086095892467429170259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (341086095892467429170259012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081741889674 : Int) * 341086095892467429170259012500000 ≤ (335573638869775767333566520226649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177852495916437756199683518802624 rfl
  have hInt18 : (335573638869775767333566520226649 : Int) * 1099511627776 < ((1081741889674 : Int)+1) * 341086095892467429170259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163233599976029672970575493697375 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK)) = N3.frac (1081741889674) 1099511627776 := root129_rdn_cert (1081741889674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P04LogDown = N3.frac (540870944837) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081741889674 : Int) * 549755813888 = (540870944837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK)) = q11EdgeS004G036082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P04LogUp_exact : rup (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK) = q11EdgeS004G036082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogArgument = N3.frac (335573638869775767333566520226649) (170543047946233714585129506250000) := rfl
  have hInt10 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341086095892467429170259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (335573638869775767333566520226649 : Int) * 1 * (341086095892467429170259012500000 : Int) = (335573638869775767333566520226649 : Int) * 170543047946233714585129506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK) = N3.frac (335573638869775767333566520226649) (341086095892467429170259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (341086095892467429170259012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081741889675 : Int)-1) * 341086095892467429170259012500000 < (335573638869775767333566520226649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177852495916437756199683518802623 rfl
  have hInt18 : (335573638869775767333566520226649 : Int) * 1099511627776 ≤ (1081741889675 : Int) * 341086095892467429170259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163233599976029672970575493697376 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK)) = N3.frac (1081741889675) 1099511627776 := root129_rup_cert (1081741889675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P04LogUp = N3.frac (1081741889675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081741889675 : Int) * 1099511627776 = (1081741889675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P04LogArgument / pow2z q11EdgeS004G036082P04LogK)) = q11EdgeS004G036082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P04LogY_exact : logCoordinate q11EdgeS004G036082P04LogDown = q11EdgeS004G036082P04LogY := by
  have hBridge1 : q11EdgeS004G036082P04LogDown = N3.frac (540870944837) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((540870944837 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-8884869051 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P04LogDown - (1 : Rat)) = N3.frac (-8884869051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((540870944837 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1090626758725 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P04LogDown + (1 : Rat)) = N3.frac (1090626758725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8884869051 : Int) * 549755813888 * (1090626758725 : Int) = (-8884869051 : Int) * 549755813888 * (1090626758725 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P04LogDown - (1 : Rat)) / (q11EdgeS004G036082P04LogDown + (1 : Rat))) = N3.frac (-8884869051) (1090626758725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P04LogDown = ((q11EdgeS004G036082P04LogDown - (1 : Rat)) / (q11EdgeS004G036082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P04LogDown = N3.frac (-8884869051) (1090626758725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt23 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8884869051 : Int) * 1090626758725 = (-8884869051 : Int) * 1090626758725 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P04LogDown = q11EdgeS004G036082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P04LogH0 : Rat := ((26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876 : Rat) / 26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875)
def q11EdgeS004G036082P04LogH1 : Rat := ((22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203 : Rat) / 66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625)
def q11EdgeS004G036082P04LogH2 : Rat := ((3702543442482676045500326985548656540495042713348785069844879590037926176 : Rat) / 18511839618249647230041280144798797495766082437095071352404618996826171875)
def q11EdgeS004G036082P04LogH3 : Rat := ((2223420775221351044111325571708678244361888331201 : Rat) / 15563142037037256163360311627786850945796723046875)
def q11EdgeS004G036082P04LogH4 : Rat := ((13084844463399473758647284 : Rat) / 117757205957852936998936875)
def q11EdgeS004G036082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P04LogP1 : Rat := ((78940898053417640601 : Rat) / 1189466726846999363625625)
def q11EdgeS004G036082P04LogP2 : Rat := ((6231665385480077039021843723377603641201 : Rat) / 1414831094276114196669119238889713722345156640625)
def q11EdgeS004G036082P04LogP3 : Rat := ((491933261898194304476832264255352725128249231616303974001801 : Rat) / 1682894510749967930003752740436254317796916585190461032036783545166015625)
def q11EdgeS004G036082P04LogP4 : Rat := ((38833653476590557157641909543099436651324650272987786235504956572494253544722401 : Rat) / 2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625)
def q11EdgeS004G036082P04LogP5 : Rat := ((3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001 : Rat) / 2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625)
def q11EdgeS004G036082P04LogP6 : Rat := ((241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601 : Rat) / 2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625)
theorem q11EdgeS004G036082P04LogH6_exact : hsum (q11EdgeS004G036082P04LogY ^ 2) 6 0 = q11EdgeS004G036082P04LogH6 := by
  have hBridge1 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt2 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge6 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge8 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P04LogH5_exact : hsum (q11EdgeS004G036082P04LogY ^ 2) 5 1 = q11EdgeS004G036082P04LogH5 := by
  have hBridge1 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt2 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge6 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge8 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78940898053417640601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1189466726846999363625625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH6)) = q11EdgeS004G036082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 5 0 q11EdgeS004G036082P04LogH6 q11EdgeS004G036082P04LogH5 q11EdgeS004G036082P04LogH6_exact hBridge32
theorem q11EdgeS004G036082P04LogH4_exact : hsum (q11EdgeS004G036082P04LogY ^ 2) 4 2 = q11EdgeS004G036082P04LogH4 := by
  have hBridge1 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt2 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge6 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge8 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogH4 = N3.frac (13084844463399473758647284) (117757205957852936998936875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13084133995316992999881875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78940898053417640601 : Int) * (1 : Int) * (13084133995316992999881875 : Int) = (78940898053417640601 : Int) * 1189466726846999363625625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH5) = N3.frac (78940898053417640601) (13084133995316992999881875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13084133995316992999881875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117757205957852936998936875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13084133995316992999881875 + (78940898053417640601 : Int) * 9) * (117757205957852936998936875 : Int) = (13084844463399473758647284 : Int) * 9 * 13084133995316992999881875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH5)) = N3.frac (13084844463399473758647284) (117757205957852936998936875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117757205957852936998936875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117757205957852936998936875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13084844463399473758647284 : Int) * 117757205957852936998936875 = (13084844463399473758647284 : Int) * 117757205957852936998936875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH5)) = q11EdgeS004G036082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 4 1 q11EdgeS004G036082P04LogH5 q11EdgeS004G036082P04LogH4 q11EdgeS004G036082P04LogH5_exact hBridge32
theorem q11EdgeS004G036082P04LogH3_exact : hsum (q11EdgeS004G036082P04LogY ^ 2) 3 3 = q11EdgeS004G036082P04LogH3 := by
  have hBridge1 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt2 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge6 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge8 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogH3 = N3.frac (2223420775221351044111325571708678244361888331201) (15563142037037256163360311627786850945796723046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P04LogH4 = N3.frac (13084844463399473758647284) (117757205957852936998936875) := rfl
  have hInt19 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117757205957852936998936875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15563142037037256163360311627786850945796723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78940898053417640601 : Int) * (13084844463399473758647284 : Int) * (15563142037037256163360311627786850945796723046875 : Int) = (114769930314449345566767739128109248070753076 : Int) * 1189466726846999363625625 * 117757205957852936998936875 := rfl
  have hBridge23 : ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH4) = N3.frac (114769930314449345566767739128109248070753076) (15563142037037256163360311627786850945796723046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15563142037037256163360311627786850945796723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15563142037037256163360311627786850945796723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15563142037037256163360311627786850945796723046875 + (114769930314449345566767739128109248070753076 : Int) * 7) * (15563142037037256163360311627786850945796723046875 : Int) = (2223420775221351044111325571708678244361888331201 : Int) * 7 * 15563142037037256163360311627786850945796723046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH4)) = N3.frac (2223420775221351044111325571708678244361888331201) (15563142037037256163360311627786850945796723046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15563142037037256163360311627786850945796723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15563142037037256163360311627786850945796723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2223420775221351044111325571708678244361888331201 : Int) * 15563142037037256163360311627786850945796723046875 = (2223420775221351044111325571708678244361888331201 : Int) * 15563142037037256163360311627786850945796723046875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH4)) = q11EdgeS004G036082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 3 2 q11EdgeS004G036082P04LogH4 q11EdgeS004G036082P04LogH3 q11EdgeS004G036082P04LogH4_exact hBridge32
theorem q11EdgeS004G036082P04LogH2_exact : hsum (q11EdgeS004G036082P04LogY ^ 2) 2 4 = q11EdgeS004G036082P04LogH2 := by
  have hBridge1 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt2 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge6 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge8 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogH2 = N3.frac (3702543442482676045500326985548656540495042713348785069844879590037926176) (18511839618249647230041280144798797495766082437095071352404618996826171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P04LogH3 = N3.frac (2223420775221351044111325571708678244361888331201) (15563142037037256163360311627786850945796723046875) := rfl
  have hInt19 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15563142037037256163360311627786850945796723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78940898053417640601 : Int) * (2223420775221351044111325571708678244361888331201 : Int) * (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) = (175518832746599492070956588897041341826225929770799363955790672691801 : Int) * 1189466726846999363625625 * 15563142037037256163360311627786850945796723046875 := rfl
  have hBridge23 : ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH3) = N3.frac (175518832746599492070956588897041341826225929770799363955790672691801) (18511839618249647230041280144798797495766082437095071352404618996826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18511839618249647230041280144798797495766082437095071352404618996826171875 + (175518832746599492070956588897041341826225929770799363955790672691801 : Int) * 5) * (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) = (3702543442482676045500326985548656540495042713348785069844879590037926176 : Int) * 5 * 18511839618249647230041280144798797495766082437095071352404618996826171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH3)) = N3.frac (3702543442482676045500326985548656540495042713348785069844879590037926176) (18511839618249647230041280144798797495766082437095071352404618996826171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3702543442482676045500326985548656540495042713348785069844879590037926176 : Int) * 18511839618249647230041280144798797495766082437095071352404618996826171875 = (3702543442482676045500326985548656540495042713348785069844879590037926176 : Int) * 18511839618249647230041280144798797495766082437095071352404618996826171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH3)) = q11EdgeS004G036082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 2 3 q11EdgeS004G036082P04LogH3 q11EdgeS004G036082P04LogH2 q11EdgeS004G036082P04LogH3_exact hBridge32
theorem q11EdgeS004G036082P04LogH1_exact : hsum (q11EdgeS004G036082P04LogY ^ 2) 1 5 = q11EdgeS004G036082P04LogH1 := by
  have hBridge1 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt2 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge6 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge8 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogH1 = N3.frac (22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203) (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P04LogH2 = N3.frac (3702543442482676045500326985548656540495042713348785069844879590037926176) (18511839618249647230041280144798797495766082437095071352404618996826171875) := rfl
  have hInt19 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18511839618249647230041280144798797495766082437095071352404618996826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22019217278636014117569254378669745880669586070967190176794782716066095874687137609742889404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78940898053417640601 : Int) * (3702543442482676045500326985548656540495042713348785069844879590037926176 : Int) * (22019217278636014117569254378669745880669586070967190176794782716066095874687137609742889404296875 : Int) = (292282104431374931395013575700092360142271892218661874906356781560434207151912208428938271776 : Int) * 1189466726846999363625625 * 18511839618249647230041280144798797495766082437095071352404618996826171875 := rfl
  have hBridge23 : ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH2) = N3.frac (292282104431374931395013575700092360142271892218661874906356781560434207151912208428938271776) (22019217278636014117569254378669745880669586070967190176794782716066095874687137609742889404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22019217278636014117569254378669745880669586070967190176794782716066095874687137609742889404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22019217278636014117569254378669745880669586070967190176794782716066095874687137609742889404296875 + (292282104431374931395013575700092360142271892218661874906356781560434207151912208428938271776 : Int) * 3) * (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 : Int) = (22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203 : Int) * 3 * 22019217278636014117569254378669745880669586070967190176794782716066095874687137609742889404296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH2)) = N3.frac (22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203) (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203 : Int) * 66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 = (22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203 : Int) * 66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH2)) = q11EdgeS004G036082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 1 4 q11EdgeS004G036082P04LogH2 q11EdgeS004G036082P04LogH1 q11EdgeS004G036082P04LogH2_exact hBridge32
theorem q11EdgeS004G036082P04LogH0_exact : hsum (q11EdgeS004G036082P04LogY ^ 2) 0 6 = q11EdgeS004G036082P04LogH0 := by
  have hBridge1 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt2 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge6 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge8 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P04LogH0 = N3.frac (26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876) (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P04LogH1 = N3.frac (22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203) (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625) := rfl
  have hInt19 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78940898053417640601 : Int) * (22020094124949308242363439419396846157750012886643846162419501786410777177308593346368176219112203 : Int) * (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) = (579428668481428023699235095056640954596070837676938453805702950374776322091537980963230853734705737824888229049118001 : Int) * 1189466726846999363625625 * 66057651835908042352707763136009237642008758212901570530384348148198287624061412829228668212890625 := rfl
  have hBridge23 : ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH1) = N3.frac (579428668481428023699235095056640954596070837676938453805702950374776322091537980963230853734705737824888229049118001) (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 + (579428668481428023699235095056640954596070837676938453805702950374776322091537980963230853734705737824888229049118001 : Int) * 1) * (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) = (26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876 : Int) * 1 * 26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH1)) = N3.frac (26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876) (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876 : Int) * 26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 = (26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876 : Int) * 26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P04LogY ^ 2) * q11EdgeS004G036082P04LogH1)) = q11EdgeS004G036082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 0 5 q11EdgeS004G036082P04LogH1 q11EdgeS004G036082P04LogH0 q11EdgeS004G036082P04LogH1_exact hBridge32
theorem q11EdgeS004G036082P04LogP0_exact : (q11EdgeS004G036082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P04LogP0 := by
  have hBridge1 : q11EdgeS004G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P04LogP1_exact : (q11EdgeS004G036082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P04LogP1 := by
  have hBridge1 : q11EdgeS004G036082P04LogP1 = N3.frac (78940898053417640601) (1189466726846999363625625) := rfl
  have hBridge2 : q11EdgeS004G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt4 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge8 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge10 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78940898053417640601 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1 * 1189466726846999363625625 := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogP0 * (q11EdgeS004G036082P04LogY ^ 2)) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78940898053417640601 : Int) * 1189466726846999363625625 = (78940898053417640601 : Int) * 1189466726846999363625625 := rfl
  have hBridge19 : (q11EdgeS004G036082P04LogP0 * (q11EdgeS004G036082P04LogY ^ 2)) = q11EdgeS004G036082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 0 q11EdgeS004G036082P04LogP0 q11EdgeS004G036082P04LogP1 q11EdgeS004G036082P04LogP0_exact hBridge19
theorem q11EdgeS004G036082P04LogP2_exact : (q11EdgeS004G036082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P04LogP2 := by
  have hBridge1 : q11EdgeS004G036082P04LogP2 = N3.frac (6231665385480077039021843723377603641201) (1414831094276114196669119238889713722345156640625) := rfl
  have hBridge2 : q11EdgeS004G036082P04LogP1 = N3.frac (78940898053417640601) (1189466726846999363625625) := rfl
  have hBridge3 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt4 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge8 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge10 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge9.trans hBridge8
  have hInt11 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1414831094276114196669119238889713722345156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78940898053417640601 : Int) * (78940898053417640601 : Int) * (1414831094276114196669119238889713722345156640625 : Int) = (6231665385480077039021843723377603641201 : Int) * 1189466726846999363625625 * 1189466726846999363625625 := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogP1 * (q11EdgeS004G036082P04LogY ^ 2)) = N3.frac (6231665385480077039021843723377603641201) (1414831094276114196669119238889713722345156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1414831094276114196669119238889713722345156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1414831094276114196669119238889713722345156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6231665385480077039021843723377603641201 : Int) * 1414831094276114196669119238889713722345156640625 = (6231665385480077039021843723377603641201 : Int) * 1414831094276114196669119238889713722345156640625 := rfl
  have hBridge19 : (q11EdgeS004G036082P04LogP1 * (q11EdgeS004G036082P04LogY ^ 2)) = q11EdgeS004G036082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 1 q11EdgeS004G036082P04LogP1 q11EdgeS004G036082P04LogP2 q11EdgeS004G036082P04LogP1_exact hBridge19
theorem q11EdgeS004G036082P04LogP3_exact : (q11EdgeS004G036082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P04LogP3 := by
  have hBridge1 : q11EdgeS004G036082P04LogP3 = N3.frac (491933261898194304476832264255352725128249231616303974001801) (1682894510749967930003752740436254317796916585190461032036783545166015625) := rfl
  have hBridge2 : q11EdgeS004G036082P04LogP2 = N3.frac (6231665385480077039021843723377603641201) (1414831094276114196669119238889713722345156640625) := rfl
  have hBridge3 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt4 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge8 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge10 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge9.trans hBridge8
  have hInt11 : (1414831094276114196669119238889713722345156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1682894510749967930003752740436254317796916585190461032036783545166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6231665385480077039021843723377603641201 : Int) * (78940898053417640601 : Int) * (1682894510749967930003752740436254317796916585190461032036783545166015625 : Int) = (491933261898194304476832264255352725128249231616303974001801 : Int) * 1414831094276114196669119238889713722345156640625 * 1189466726846999363625625 := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogP2 * (q11EdgeS004G036082P04LogY ^ 2)) = N3.frac (491933261898194304476832264255352725128249231616303974001801) (1682894510749967930003752740436254317796916585190461032036783545166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1682894510749967930003752740436254317796916585190461032036783545166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1682894510749967930003752740436254317796916585190461032036783545166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491933261898194304476832264255352725128249231616303974001801 : Int) * 1682894510749967930003752740436254317796916585190461032036783545166015625 = (491933261898194304476832264255352725128249231616303974001801 : Int) * 1682894510749967930003752740436254317796916585190461032036783545166015625 := rfl
  have hBridge19 : (q11EdgeS004G036082P04LogP2 * (q11EdgeS004G036082P04LogY ^ 2)) = q11EdgeS004G036082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 2 q11EdgeS004G036082P04LogP2 q11EdgeS004G036082P04LogP3 q11EdgeS004G036082P04LogP2_exact hBridge19
theorem q11EdgeS004G036082P04LogP4_exact : (q11EdgeS004G036082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P04LogP4 := by
  have hBridge1 : q11EdgeS004G036082P04LogP4 = N3.frac (38833653476590557157641909543099436651324650272987786235504956572494253544722401) (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625) := rfl
  have hBridge2 : q11EdgeS004G036082P04LogP3 = N3.frac (491933261898194304476832264255352725128249231616303974001801) (1682894510749967930003752740436254317796916585190461032036783545166015625) := rfl
  have hBridge3 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt4 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge8 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge10 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge9.trans hBridge8
  have hInt11 : (1682894510749967930003752740436254317796916585190461032036783545166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491933261898194304476832264255352725128249231616303974001801 : Int) * (78940898053417640601 : Int) * (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 : Int) = (38833653476590557157641909543099436651324650272987786235504956572494253544722401 : Int) * 1682894510749967930003752740436254317796916585190461032036783545166015625 * 1189466726846999363625625 := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogP3 * (q11EdgeS004G036082P04LogY ^ 2)) = N3.frac (38833653476590557157641909543099436651324650272987786235504956572494253544722401) (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38833653476590557157641909543099436651324650272987786235504956572494253544722401 : Int) * 2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 = (38833653476590557157641909543099436651324650272987786235504956572494253544722401 : Int) * 2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 := rfl
  have hBridge19 : (q11EdgeS004G036082P04LogP3 * (q11EdgeS004G036082P04LogY ^ 2)) = q11EdgeS004G036082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 3 q11EdgeS004G036082P04LogP3 q11EdgeS004G036082P04LogP4 q11EdgeS004G036082P04LogP3_exact hBridge19
theorem q11EdgeS004G036082P04LogP5_exact : (q11EdgeS004G036082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P04LogP5 := by
  have hBridge1 : q11EdgeS004G036082P04LogP5 = N3.frac (3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001) (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625) := rfl
  have hBridge2 : q11EdgeS004G036082P04LogP4 = N3.frac (38833653476590557157641909543099436651324650272987786235504956572494253544722401) (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625) := rfl
  have hBridge3 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt4 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge8 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge10 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge9.trans hBridge8
  have hInt11 : (2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38833653476590557157641909543099436651324650272987786235504956572494253544722401 : Int) * (78940898053417640601 : Int) * (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 : Int) = (3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001 : Int) * 2001747025330546737960841307151795080060871460997017288799525701460554170426103419067535400390625 * 1189466726846999363625625 := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogP4 * (q11EdgeS004G036082P04LogY ^ 2)) = N3.frac (3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001) (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001 : Int) * 2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 = (3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001 : Int) * 2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 := rfl
  have hBridge19 : (q11EdgeS004G036082P04LogP4 * (q11EdgeS004G036082P04LogY ^ 2)) = q11EdgeS004G036082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 4 q11EdgeS004G036082P04LogP4 q11EdgeS004G036082P04LogP5 q11EdgeS004G036082P04LogP4_exact hBridge19
theorem q11EdgeS004G036082P04LogP6_exact : (q11EdgeS004G036082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P04LogP6 := by
  have hBridge1 : q11EdgeS004G036082P04LogP6 = N3.frac (241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601) (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625) := rfl
  have hBridge2 : q11EdgeS004G036082P04LogP5 = N3.frac (3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001) (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625) := rfl
  have hBridge3 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hInt4 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge8 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge10 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge9.trans hBridge8
  have hInt11 : (2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3065563480137282704980868450844302857178318608731628107317278858874516990603680333645849496931803001 : Int) * (78940898053417640601 : Int) * (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 : Int) = (241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601 : Int) * 2381011482195642952786722760040389887941321777323892775926204002768583032386804077769829542986891329508686161041259765625 * 1189466726846999363625625 := rfl
  have hBridge15 : (q11EdgeS004G036082P04LogP5 * (q11EdgeS004G036082P04LogY ^ 2)) = N3.frac (241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601) (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601 : Int) * 2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 = (241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601 : Int) * 2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 := rfl
  have hBridge19 : (q11EdgeS004G036082P04LogP5 * (q11EdgeS004G036082P04LogY ^ 2)) = q11EdgeS004G036082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04LogY ^ 2) 5 q11EdgeS004G036082P04LogP5 q11EdgeS004G036082P04LogP6 q11EdgeS004G036082P04LogP5_exact hBridge19
def q11EdgeS004G036082P04LogPositive : QI := ⟨((372104243957 : Rat) / 549755813888), ((186052121979 : Rat) / 274877906944)⟩
theorem q11EdgeS004G036082P04LogPositive_exact : logPos q11EdgeS004G036082P04LogArgument q11EdgeS004G036082P04LogK = q11EdgeS004G036082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P04LogArgument q11EdgeS004G036082P04LogK q11EdgeS004G036082P04LogDown q11EdgeS004G036082P04LogUp q11EdgeS004G036082P04LogY q11EdgeS004G036082P04LogH0 q11EdgeS004G036082P04LogP6 q11EdgeS004G036082P04LogPositive
    q11EdgeS004G036082P04LogDown_exact q11EdgeS004G036082P04LogUp_exact q11EdgeS004G036082P04LogY_exact q11EdgeS004G036082P04LogH0_exact q11EdgeS004G036082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P04LogDown = N3.frac (540870944837) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G036082P04LogUp = N3.frac (1081741889675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P04LogY = N3.frac (-8884869051) (1090626758725) := rfl
  have hBridge7 : q11EdgeS004G036082P04LogH0 = N3.frac (26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876) (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875) := rfl
  have hBridge8 : q11EdgeS004G036082P04LogP6 = N3.frac (241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601) (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (540870944837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540870944836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1090626758725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090626758724 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8884869051 : Int) * 1 < (0 : Int) * 1090626758725 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8884869050 rfl
  have hBridge16 : q11EdgeS004G036082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082P04LogY) = N3.frac (8884869051) (1090626758725) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8884869051) (1090626758725))
  have hInt18 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8884869051 : Int) * (26191705732820553908677649595539345408309135621400497473642049733404788132576936393449088203709539330333372659682906539876 : Int) * (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 : Int) = (-232709875658436614359887129226830197671084797323142933279565935928531002934344907038551362925308069389546248256466211789869769777676 : Int) * 1090626758725 * 26191126304152072480653950360444288767354539550562820535188244030454413356254844855468124972855804624595547771453857421875 := rfl
  have hBridge22 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0) = N3.frac (-232709875658436614359887129226830197671084797323142933279565935928531002934344907038551362925308069389546248256466211789869769777676) (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-232709875658436614359887129226830197671084797323142933279565935928531002934344907038551362925308069389546248256466211789869769777676 : Int) * (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 : Int) = (-465419751316873228719774258453660395342169594646285866559131871857062005868689814077102725850616138779092496512932423579739539555352 : Int) * 1 * 28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) = N3.frac (-465419751316873228719774258453660395342169594646285866559131871857062005868689814077102725850616138779092496512932423579739539555352) (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3088801053054186435178901969617849834555990058797155428175529465909216729372502176691466766699854310320296477077419262509675220093206106944382190704345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8884869051 : Int) * (241998334161797428232582998004919269217682822136534220204362814734233900915166435604478463351230530100474602914351243601 : Int) * (3088801053054186435178901969617849834555990058797155428175529465909216729372502176691466766699854310320296477077419262509675220093206106944382190704345703125 : Int) = (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651 : Int) * 1090626758725 * 2832133934312373924721211428589368562722076410694161632170647955609298338484155256064654711188536275311711797810510173726230311453342437744140625 := rfl
  have hBridge32 : ((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) = N3.frac (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651) (3088801053054186435178901969617849834555990058797155428175529465909216729372502176691466766699854310320296477077419262509675220093206106944382190704345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1090626758725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8884869051 : Int) * (-8884869051 : Int) * (1189466726846999363625625 : Int) = (78940898053417640601 : Int) * 1090626758725 * 1090626758725 := rfl
  have hBridge37 : (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) = N3.frac (78940898053417640601) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082P04LogY ^ 2) = (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogY) := pow_two q11EdgeS004G036082P04LogY
  have hBridge39 : (q11EdgeS004G036082P04LogY ^ 2) = N3.frac (78940898053417640601) (1189466726846999363625625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1189466726846999363625625 - (78940898053417640601 : Int) * 1) * (1189466726846999363625625 : Int) = (1189387785948945945985024 : Int) * 1 * 1189466726846999363625625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2)) = N3.frac (1189387785948945945985024) (1189466726846999363625625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3088801053054186435178901969617849834555990058797155428175529465909216729372502176691466766699854310320296477077419262509675220093206106944382190704345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1189466726846999363625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3088596059737826267928718703799044643082616904234976336041998871163764613673053056634939155994946057197460819555905970779199924406845440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1189387785948945945985024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651 : Int) * 1189466726846999363625625 * (3088596059737826267928718703799044643082616904234976336041998871163764613673053056634939155994946057197460819555905970779199924406845440000000000000000000000 : Int) = (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651 : Int) * 3088801053054186435178901969617849834555990058797155428175529465909216729372502176691466766699854310320296477077419262509675220093206106944382190704345703125 * (1189387785948945945985024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))) = N3.frac (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651) (3088596059737826267928718703799044643082616904234976336041998871163764613673053056634939155994946057197460819555905970779199924406845440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3088596059737826267928718703799044643082616904234976336041998871163764613673053056634939155994946057197460819555905970779199924406845440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651 : Int) * (1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 : Int) = (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651 : Int) * 1 * 3088596059737826267928718703799044643082616904234976336041998871163764613673053056634939155994946057197460819555905970779199924406845440000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2)))) = N3.frac (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651) (1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G036082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G036082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1081741889675 : Int) * 549755813888 - (540870944837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G036082P04LogUp - q11EdgeS004G036082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081741889674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (540870944837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1081741889674 : Int) = (1 : Int) * 1099511627776 * (540870944837 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082P04LogUp - q11EdgeS004G036082P04LogDown) / q11EdgeS004G036082P04LogDown) = N3.frac (1) (1081741889674) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-465419751316873228719774258453660395342169594646285866559131871857062005868689814077102725850616138779092496512932423579739539555352 : Int) * 1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 - (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651 : Int) * 28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375) * (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 : Int) = (-55356456755568486882631562385877293280931725896834769968642651193593314108345187075958256888071211624917280956862517852528820496150680459189063996411828677 : Int) * 28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 * 1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) = N3.frac (-55356456755568486882631562385877293280931725896834769968642651193593314108345187075958256888071211624917280956862517852528820496150680459189063996411828677) (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-55356456755568486882631562385877293280931725896834769968642651193593314108345187075958256888071211624917280956862517852528820496150680459189063996411828677 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000) * (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 : Int) = (2299580359009845275723982389264612507999595278378931001444546946202369151781102382970503424046112931121690046836591082057575283460037766401519544106653230651 : Int) * 3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) + ((q11EdgeS004G036082P04LogK : Rat) * L2.lo)) = N3.frac (2299580359009845275723982389264612507999595278378931001444546946202369151781102382970503424046112931121690046836591082057575283460037766401519544106653230651) (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-465419751316873228719774258453660395342169594646285866559131871857062005868689814077102725850616138779092496512932423579739539555352 : Int) * 1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 + (2150123509587709996635070308762701960825727088335230589496162067807441576436162840216215176025385879656030719845233768013886692651 : Int) * 28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375) * (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) = (-276782283777842434413157764626669255475038703512627057063770117801970627166652966464225792676641376529003920027578716704154750048077565700802423676551905063 : Int) * 28564743188454463319066888149978400109277807062945147209786224394658827027603570149796942231698954804524507680046617600917816162109375 * 1544298029868913133964359351899522321541308452117488168020999435581882306836526528317469577997473028598730409777952985389599962203422720000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) = N3.frac (-276782283777842434413157764626669255475038703512627057063770117801970627166652966464225792676641376529003920027578716704154750048077565700802423676551905063) (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081741889674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-276782283777842434413157764626669255475038703512627057063770117801970627166652966464225792676641376529003920027578716704154750048077565700802423676551905063 : Int) * 1081741889674 + (1 : Int) * 16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000) * (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) = (-276782283762138800773087276979869396551435865550930928101984873551354629096076702891582180126725256474482542056018418039668215091103485700802423676551905063 : Int) * 16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 * 1081741889674 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) + ((q11EdgeS004G036082P04LogUp - q11EdgeS004G036082P04LogDown) / q11EdgeS004G036082P04LogDown)) = N3.frac (-276782283762138800773087276979869396551435865550930928101984873551354629096076702891582180126725256474482542056018418039668215091103485700802423676551905063) (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-276782283762138800773087276979869396551435865550930928101984873551354629096076702891582180126725256474482542056018418039668215091103485700802423676551905063 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000) * (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Int) = (11497901795064930012276969759601137654324807108698792674500917506401750070199392141132126929919397249070046262269221784825438339197396231442026216423011041497 : Int) * 16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) + ((q11EdgeS004G036082P04LogUp - q11EdgeS004G036082P04LogDown) / q11EdgeS004G036082P04LogDown)) + ((q11EdgeS004G036082P04LogK : Rat) * L2.hi)) = N3.frac (11497901795064930012276969759601137654324807108698792674500917506401750070199392141132126929919397249070046262269221784825438339197396231442026216423011041497) (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744208487914 : Int) * 3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 ≤ (2299580359009845275723982389264612507999595278378931001444546946202369151781102382970503424046112931121690046836591082057575283460037766401519544106653230651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2544734384271676482780999003599065392890053743956908760248630912100787404808500144294018184921672591281958259861878752737030904153382564583721384650186162176 rfl
  have hInt115 : (2299580359009845275723982389264612507999595278378931001444546946202369151781102382970503424046112931121690046836591082057575283460037766401519544106653230651 : Int) * 1099511627776 < ((744208487914 : Int)+1) * 3397455665711608894721590574178949107390878594658473969646198758280141075040358362298433071594440662917206901511496567857119916847529984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852721281439932411940591570579883714500824850701565209397567846179353670231858218004414886672768071635248641649617815120089012694147419416278615349813837823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) + ((q11EdgeS004G036082P04LogK : Rat) * L2.lo))) = N3.frac (744208487914) 1099511627776 := root129_rdn_cert (744208487914 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744208487916 : Int)-1) * 16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 < (11497901795064930012276969759601137654324807108698792674500917506401750070199392141132126929919397249070046262269221784825438339197396231442026216423011041497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13002721397069953968612477632591521332010158867522408733211243156717699952713703279083826452759263025890712409880698923993040837349560194931334419587553820671 rfl
  have hInt119 : (11497901795064930012276969759601137654324807108698792674500917506401750070199392141132126929919397249070046262269221784825438339197396231442026216423011041497 : Int) * 1099511627776 ≤ (744208487916 : Int) * 16987278328558044473607952870894745536954392973292369848230993791400705375201791811492165357972203314586034507557482839285599584237649920000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3984556931488090504995475238303224204944234105769961115019750634683005422488088532408338905212940288695322097676783915292558746888089725068665580412446179328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) + ((q11EdgeS004G036082P04LogUp - q11EdgeS004G036082P04LogDown) / q11EdgeS004G036082P04LogDown)) + ((q11EdgeS004G036082P04LogK : Rat) * L2.hi))) = N3.frac (744208487916) 1099511627776 := root129_rup_cert (744208487916 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082P04LogPositive.lo = N3.frac (372104243957) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G036082P04LogPositive.hi = N3.frac (186052121979) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744208487914 : Int) * 549755813888 = (372104243957 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) + ((q11EdgeS004G036082P04LogK : Rat) * L2.lo))) = q11EdgeS004G036082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744208487916 : Int) * 274877906944 = (186052121979 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082P04LogY * q11EdgeS004G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P04LogY) * q11EdgeS004G036082P04LogP6) / ((1 : Rat) - (q11EdgeS004G036082P04LogY ^ 2))))) + ((q11EdgeS004G036082P04LogUp - q11EdgeS004G036082P04LogDown) / q11EdgeS004G036082P04LogDown)) + ((q11EdgeS004G036082P04LogK : Rat) * L2.hi))) = q11EdgeS004G036082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082P04LogValue : QI := ⟨((372104243957 : Rat) / 549755813888), ((186052121979 : Rat) / 274877906944)⟩
theorem q11EdgeS004G036082P04LogValue_exact : logI q11EdgeS004G036082P04LogArgument = q11EdgeS004G036082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P04LogArgument q11EdgeS004G036082P04LogK q11EdgeS004G036082P04LogPositive q11EdgeS004G036082P04LogValue q11EdgeS004G036082P04LogK_exact q11EdgeS004G036082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P04LogArgument = N3.frac (335573638869775767333566520226649) (170543047946233714585129506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (170543047946233714585129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170543047946233714585129506249999 rfl
  have hInt7 : (0 : Int) * 170543047946233714585129506250000 < (335573638869775767333566520226649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335573638869775767333566520226648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P04LogPositive.lo = N3.frac (372104243957) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082P04LogPositive.hi = N3.frac (186052121979) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G036082P04LogValue.lo = N3.frac (372104243957) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082P04LogValue.hi = N3.frac (186052121979) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372104243957 : Int) * 549755813888 = (372104243957 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082P04LogPositive.lo = q11EdgeS004G036082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186052121979 : Int) * 274877906944 = (186052121979 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G036082P04LogPositive.hi = q11EdgeS004G036082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P04AtanMagnitude : Rat := ((12625733900813093 : Rat) / 13272696875000000)
def q11EdgeS004G036082P04AtanReduced : Rat := ((12625733900813093 : Rat) / 13272696875000000)
def q11EdgeS004G036082P04AtanRatio : Rat := ((10684844978252372 : Rat) / 90967989202439279)
def q11EdgeS004G036082P04AtanDown : Rat := ((32286388315 : Rat) / 274877906944)
def q11EdgeS004G036082P04AtanUp : Rat := ((129145553261 : Rat) / 1099511627776)
def q11EdgeS004G036082P04AtanIndex : Nat := 3
theorem q11EdgeS004G036082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P04AtanArgument = q11EdgeS004G036082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P04AtanArgument = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt5 : (0 : Int) * 13272696875000000 ≤ (12625733900813093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12625733900813093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P04AtanMagnitude = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hInt8 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12625733900813093 : Int) * 13272696875000000 = (12625733900813093 : Int) * 13272696875000000 := rfl
  have hBridge11 : q11EdgeS004G036082P04AtanArgument = q11EdgeS004G036082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P04AtanMagnitude = q11EdgeS004G036082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P04AtanMagnitude = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (12625733900813093 : Int) * 1 ≤ (1 : Int) * 13272696875000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646962974186907 rfl
  have hBridge6 : q11EdgeS004G036082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P04AtanReduced = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hInt8 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12625733900813093 : Int) * 13272696875000000 = (12625733900813093 : Int) * 13272696875000000 := rfl
  have hBridge11 : q11EdgeS004G036082P04AtanMagnitude = q11EdgeS004G036082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P04AtanIndex_exact : atIdx q11EdgeS004G036082P04AtanReduced = q11EdgeS004G036082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P04AtanReduced = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt12 : (1 : Int) * 13272696875000000 ≤ (12625733900813093 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87733174331504744 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt24 : (3 : Int) * 13272696875000000 ≤ (12625733900813093 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61187780581504744 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt36 : (5 : Int) * 13272696875000000 ≤ (12625733900813093 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34642386831504744 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G036082P04AtanIndex]
theorem q11EdgeS004G036082P04AtanRatio_exact : (q11EdgeS004G036082P04AtanReduced - (q11EdgeS004G036082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P04AtanReduced * ((q11EdgeS004G036082P04AtanIndex : Rat) / 4)) = q11EdgeS004G036082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P04AtanReduced = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G036082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12625733900813093 : Int) * 4 - (3 : Int) * 13272696875000000) * (13272696875000000 : Int) = (2671211244563093 : Int) * 13272696875000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082P04AtanReduced - ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2671211244563093) (13272696875000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12625733900813093 : Int) * (3 : Int) * (53090787500000000 : Int) = (37877201702439279 : Int) * 13272696875000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082P04AtanReduced * ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (37877201702439279) (53090787500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 53090787500000000 + (37877201702439279 : Int) * 1) * (53090787500000000 : Int) = (90967989202439279 : Int) * 1 * 53090787500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P04AtanReduced * ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (90967989202439279) (53090787500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90967989202439279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90967989202439279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2671211244563093 : Int) * 53090787500000000 * (90967989202439279 : Int) = (10684844978252372 : Int) * 13272696875000000 * (90967989202439279 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P04AtanReduced - ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P04AtanReduced * ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10684844978252372) (90967989202439279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P04AtanRatio = N3.frac (10684844978252372) (90967989202439279) := rfl
  have hInt35 : (90967989202439279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (90967989202439279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10684844978252372 : Int) * 90967989202439279 = (10684844978252372 : Int) * 90967989202439279 := rfl
  have hBridge38 : ((q11EdgeS004G036082P04AtanReduced - ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P04AtanReduced * ((q11EdgeS004G036082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P04AtanDown_exact : rdn q11EdgeS004G036082P04AtanRatio = q11EdgeS004G036082P04AtanDown := by
  have hBridge1 : q11EdgeS004G036082P04AtanRatio = N3.frac (10684844978252372) (90967989202439279) := rfl
  have hInt2 : 0 < (90967989202439279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129145553260 : Int) * 90967989202439279 ≤ (10684844978252372 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73758029442585132 rfl
  have hInt4 : (10684844978252372 : Int) * 1099511627776 < ((129145553260 : Int)+1) * 90967989202439279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17209959759854146 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P04AtanRatio) = N3.frac (129145553260) 1099511627776 := root129_rdn_cert (129145553260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129145553260 : Int) * 274877906944 = (32286388315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P04AtanRatio) = q11EdgeS004G036082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P04AtanUp_exact : rup q11EdgeS004G036082P04AtanRatio = q11EdgeS004G036082P04AtanUp := by
  have hBridge1 : q11EdgeS004G036082P04AtanRatio = N3.frac (10684844978252372) (90967989202439279) := rfl
  have hInt2 : 0 < (90967989202439279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129145553261 : Int)-1) * 90967989202439279 < (10684844978252372 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73758029442585131 rfl
  have hInt4 : (10684844978252372 : Int) * 1099511627776 ≤ (129145553261 : Int) * 90967989202439279 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17209959759854147 rfl
  have hBridge5 : (rup q11EdgeS004G036082P04AtanRatio) = N3.frac (129145553261) 1099511627776 := root129_rup_cert (129145553261 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P04AtanUp = N3.frac (129145553261) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129145553261 : Int) * 1099511627776 = (129145553261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P04AtanRatio) = q11EdgeS004G036082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P04AtanH0 : Rat := ((1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G036082P04AtanH1 : Rat := ((7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G036082P04AtanH2 : Rat := ((296017339940529542147254510746587125105538206263353569912202788912713133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G036082P04AtanH3 : Rat := ((559193843334147312537786684881835175309940563279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G036082P04AtanH4 : Rat := ((821754803151214840757471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G036082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P04AtanP1 : Rat := ((1042410870426968539225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G036082P04AtanP2 : Rat := ((1086620422784310193054624884987930363600625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G036082P04AtanP3 : Rat := ((1132704940738313345300208314261729357593974097896331967547015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G036082P04AtanP4 : Rat := ((1180743943211953030526978402083955670382605964279777357340780329229063117914500390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G036082P04AtanP5 : Rat := ((1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G036082P04AtanP6 : Rat := ((1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G036082P04AtanH6_exact : hsum (-q11EdgeS004G036082P04AtanDown ^ 2) 6 0 = q11EdgeS004G036082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge8 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (-1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P04AtanH5_exact : hsum (-q11EdgeS004G036082P04AtanDown ^ 2) 5 1 = q11EdgeS004G036082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge8 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (-1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1042410870426968539225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH6)) = q11EdgeS004G036082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P04AtanDown ^ 2) 5 0 q11EdgeS004G036082P04AtanH6 q11EdgeS004G036082P04AtanH5 q11EdgeS004G036082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3939711c1c75d7ad : q11EdgeS004G036082P04AtanH4 = N3.frac (821754803151214840757471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanH4_exact : hsum (-q11EdgeS004G036082P04AtanDown ^ 2) 4 2 = q11EdgeS004G036082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge8 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (-1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P04AtanH4 = N3.frac (821754803151214840757471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3939711c1c75d7ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1042410870426968539225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1042410870426968539225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH5) = N3.frac (-1042410870426968539225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1042410870426968539225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821754803151214840757471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH5)) = N3.frac (821754803151214840757471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821754803151214840757471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821754803151214840757471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH5)) = q11EdgeS004G036082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P04AtanDown ^ 2) 4 1 q11EdgeS004G036082P04AtanH5 q11EdgeS004G036082P04AtanH4 q11EdgeS004G036082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c6a7e4b9ac2c5ea : q11EdgeS004G036082P04AtanH3 = N3.frac (559193843334147312537786684881835175309940563279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanH3_exact : hsum (-q11EdgeS004G036082P04AtanDown ^ 2) 3 3 = q11EdgeS004G036082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge8 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (-1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P04AtanH3 = N3.frac (559193843334147312537786684881835175309940563279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9c6a7e4b9ac2c5ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P04AtanH4 = N3.frac (821754803151214840757471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3939711c1c75d7ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1042410870426968539225 : Int) * (821754803151214840757471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-856606139630400051613508431452128385375299975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH4) = N3.frac (-856606139630400051613508431452128385375299975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-856606139630400051613508431452128385375299975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559193843334147312537786684881835175309940563279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH4)) = N3.frac (559193843334147312537786684881835175309940563279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559193843334147312537786684881835175309940563279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559193843334147312537786684881835175309940563279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH4)) = q11EdgeS004G036082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P04AtanDown ^ 2) 3 2 q11EdgeS004G036082P04AtanH4 q11EdgeS004G036082P04AtanH3 q11EdgeS004G036082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c33effb07384f06b : q11EdgeS004G036082P04AtanH2 = N3.frac (296017339940529542147254510746587125105538206263353569912202788912713133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanH2_exact : hsum (-q11EdgeS004G036082P04AtanDown ^ 2) 2 4 = q11EdgeS004G036082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge8 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (-1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P04AtanH2 = N3.frac (296017339940529542147254510746587125105538206263353569912202788912713133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c33effb07384f06b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P04AtanH3 = N3.frac (559193843334147312537786684881835175309940563279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9c6a7e4b9ac2c5ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1042410870426968539225 : Int) * (559193843334147312537786684881835175309940563279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-582909740967350379202670507657307960750090218755259551654808306118775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH3) = N3.frac (-582909740967350379202670507657307960750090218755259551654808306118775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-582909740967350379202670507657307960750090218755259551654808306118775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296017339940529542147254510746587125105538206263353569912202788912713133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH3)) = N3.frac (296017339940529542147254510746587125105538206263353569912202788912713133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296017339940529542147254510746587125105538206263353569912202788912713133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296017339940529542147254510746587125105538206263353569912202788912713133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH3)) = q11EdgeS004G036082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P04AtanDown ^ 2) 2 3 q11EdgeS004G036082P04AtanH3 q11EdgeS004G036082P04AtanH2 q11EdgeS004G036082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4268cda313b9ae58 : q11EdgeS004G036082P04AtanH1 = N3.frac (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanH1_exact : hsum (-q11EdgeS004G036082P04AtanDown ^ 2) 1 5 = q11EdgeS004G036082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge8 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (-1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P04AtanH1 = N3.frac (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4268cda313b9ae58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P04AtanH2 = N3.frac (296017339940529542147254510746587125105538206263353569912202788912713133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c33effb07384f06b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1042410870426968539225 : Int) * (296017339940529542147254510746587125105538206263353569912202788912713133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-61714338597776647902019877928469112581965058473945163163095190440405957462997572485696628385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH2) = N3.frac (-61714338597776647902019877928469112581965058473945163163095190440405957462997572485696628385) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-61714338597776647902019877928469112581965058473945163163095190440405957462997572485696628385 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH2)) = N3.frac (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH2)) = q11EdgeS004G036082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P04AtanDown ^ 2) 1 4 q11EdgeS004G036082P04AtanH2 q11EdgeS004G036082P04AtanH1 q11EdgeS004G036082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_844ce4aa43bce883 : q11EdgeS004G036082P04AtanH0 = N3.frac (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanH0_exact : hsum (-q11EdgeS004G036082P04AtanDown ^ 2) 0 6 = q11EdgeS004G036082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge8 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (-1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P04AtanH0 = N3.frac (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_844ce4aa43bce883
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P04AtanH1 = N3.frac (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4268cda313b9ae58
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1042410870426968539225 : Int) * (7467170629934483926946155386432592570664262124515355219188079910373387326462294893568140073311 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-7783859835976700369295907939268826598516659392950207349609703352020558877689228953295656535849948905671782079123975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH1) = N3.frac (-7783859835976700369295907939268826598516659392950207349609703352020558877689228953295656535849948905671782079123975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-7783859835976700369295907939268826598516659392950207349609703352020558877689228953295656535849948905671782079123975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH1)) = N3.frac (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P04AtanDown ^ 2)) * q11EdgeS004G036082P04AtanH1)) = q11EdgeS004G036082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P04AtanDown ^ 2) 0 5 q11EdgeS004G036082P04AtanH1 q11EdgeS004G036082P04AtanH0 q11EdgeS004G036082P04AtanH1_exact hBridge33
theorem q11EdgeS004G036082P04AtanP0_exact : (q11EdgeS004G036082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b392eb04d0f6025e : q11EdgeS004G036082P04AtanP1 = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanP1_exact : (q11EdgeS004G036082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P04AtanP1 = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b392eb04d0f6025e
  have hBridge2 : q11EdgeS004G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge10 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1042410870426968539225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04AtanP0 * (q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1042410870426968539225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1042410870426968539225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P04AtanP0 * (q11EdgeS004G036082P04AtanDown ^ 2)) = q11EdgeS004G036082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04AtanDown ^ 2) 0 q11EdgeS004G036082P04AtanP0 q11EdgeS004G036082P04AtanP1 q11EdgeS004G036082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1744b88c7dd3d251 : q11EdgeS004G036082P04AtanP2 = N3.frac (1086620422784310193054624884987930363600625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanP2_exact : (q11EdgeS004G036082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P04AtanP2 = N3.frac (1086620422784310193054624884987930363600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1744b88c7dd3d251
  have hBridge2 : q11EdgeS004G036082P04AtanP1 = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b392eb04d0f6025e
  have hBridge3 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge10 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1042410870426968539225 : Int) * (1042410870426968539225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1086620422784310193054624884987930363600625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04AtanP1 * (q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (1086620422784310193054624884987930363600625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1086620422784310193054624884987930363600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1086620422784310193054624884987930363600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P04AtanP1 * (q11EdgeS004G036082P04AtanDown ^ 2)) = q11EdgeS004G036082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04AtanDown ^ 2) 1 q11EdgeS004G036082P04AtanP1 q11EdgeS004G036082P04AtanP2 q11EdgeS004G036082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40527fca0f007041 : q11EdgeS004G036082P04AtanP3 = N3.frac (1132704940738313345300208314261729357593974097896331967547015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanP3_exact : (q11EdgeS004G036082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P04AtanP3 = N3.frac (1132704940738313345300208314261729357593974097896331967547015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40527fca0f007041
  have hBridge2 : q11EdgeS004G036082P04AtanP2 = N3.frac (1086620422784310193054624884987930363600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1744b88c7dd3d251
  have hBridge3 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge10 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1086620422784310193054624884987930363600625 : Int) * (1042410870426968539225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1132704940738313345300208314261729357593974097896331967547015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04AtanP2 * (q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (1132704940738313345300208314261729357593974097896331967547015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1132704940738313345300208314261729357593974097896331967547015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1132704940738313345300208314261729357593974097896331967547015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P04AtanP2 * (q11EdgeS004G036082P04AtanDown ^ 2)) = q11EdgeS004G036082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04AtanDown ^ 2) 2 q11EdgeS004G036082P04AtanP2 q11EdgeS004G036082P04AtanP3 q11EdgeS004G036082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_41da833db8fb77fe : q11EdgeS004G036082P04AtanP4 = N3.frac (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanP4_exact : (q11EdgeS004G036082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P04AtanP4 = N3.frac (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_41da833db8fb77fe
  have hBridge2 : q11EdgeS004G036082P04AtanP3 = N3.frac (1132704940738313345300208314261729357593974097896331967547015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40527fca0f007041
  have hBridge3 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge10 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1132704940738313345300208314261729357593974097896331967547015625 : Int) * (1042410870426968539225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04AtanP3 * (q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P04AtanP3 * (q11EdgeS004G036082P04AtanDown ^ 2)) = q11EdgeS004G036082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04AtanDown ^ 2) 3 q11EdgeS004G036082P04AtanP3 q11EdgeS004G036082P04AtanP4 q11EdgeS004G036082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_546d345eeb4b54e9 : q11EdgeS004G036082P04AtanP5 = N3.frac (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanP5_exact : (q11EdgeS004G036082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P04AtanP5 = N3.frac (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_546d345eeb4b54e9
  have hBridge2 : q11EdgeS004G036082P04AtanP4 = N3.frac (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_41da833db8fb77fe
  have hBridge3 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge10 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1180743943211953030526978402083955670382605964279777357340780329229063117914500390625 : Int) * (1042410870426968539225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04AtanP4 * (q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P04AtanP4 * (q11EdgeS004G036082P04AtanDown ^ 2)) = q11EdgeS004G036082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04AtanDown ^ 2) 4 q11EdgeS004G036082P04AtanP4 q11EdgeS004G036082P04AtanP5 q11EdgeS004G036082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_129efba511ef131c : q11EdgeS004G036082P04AtanP6 = N3.frac (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanP6_exact : (q11EdgeS004G036082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P04AtanP6 = N3.frac (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_129efba511ef131c
  have hBridge2 : q11EdgeS004G036082P04AtanP5 = N3.frac (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_546d345eeb4b54e9
  have hBridge3 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32286388315 : Int) * (32286388315 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042410870426968539225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P04AtanDown ^ 2) = (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanDown) := pow_two q11EdgeS004G036082P04AtanDown
  have hBridge10 : (q11EdgeS004G036082P04AtanDown ^ 2) = N3.frac (1042410870426968539225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1230820321594943069582738054590961843695876764484988503889212776942577921722714587678024253980848134765625 : Int) * (1042410870426968539225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P04AtanP5 * (q11EdgeS004G036082P04AtanDown ^ 2)) = N3.frac (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P04AtanP5 * (q11EdgeS004G036082P04AtanDown ^ 2)) = q11EdgeS004G036082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P04AtanDown ^ 2) 5 q11EdgeS004G036082P04AtanP5 q11EdgeS004G036082P04AtanP6 q11EdgeS004G036082P04AtanP5_exact hBridge19
def q11EdgeS004G036082P04AtanSeries : QI := ⟨((53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185 : Rat) / (9009 * 2 ^ 494)), ((53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G036082P04AtanShifted : QI := ⟨((167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G036082P04AtanPositive : QI := ⟨((167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G036082P04AtanValue : QI := ⟨((836093467455 : Rat) / 1099511627776), ((836093467457 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e5df5d53361a8f57 : q11EdgeS004G036082P04AtanSeries.lo = N3.frac (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58fb07f9806b3e4e : q11EdgeS004G036082P04AtanSeries.hi = N3.frac (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanSeries_exact : atser q11EdgeS004G036082P04AtanRatio = q11EdgeS004G036082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P04AtanRatio q11EdgeS004G036082P04AtanDown q11EdgeS004G036082P04AtanUp q11EdgeS004G036082P04AtanH0 q11EdgeS004G036082P04AtanP6 q11EdgeS004G036082P04AtanSeries
    q11EdgeS004G036082P04AtanDown_exact q11EdgeS004G036082P04AtanUp_exact q11EdgeS004G036082P04AtanH0_exact q11EdgeS004G036082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P04AtanDown = N3.frac (32286388315) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G036082P04AtanUp = N3.frac (129145553261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P04AtanH0 = N3.frac (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_844ce4aa43bce883
  have hBridge7 : q11EdgeS004G036082P04AtanP6 = N3.frac (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_129efba511ef131c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (32286388315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32286388315 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (32286388315 : Int) * (1698815533545359180512540016398201446333999547759084451455900754719372265350283705653584750628852959786765292751039993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (54848617991599375168178047696408799563934142585984188668583978864971221812140479216148798130565587102712583839524731834092881795 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanH0) = N3.frac (54848617991599375168178047696408799563934142585984188668583978864971221812140479216148798130565587102712583839524731834092881795) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32286388315 : Int) * (1283020482772985947524050077035051227068344196770123245566927575374324002032145069046824385475761067855235521571194843994140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (41424097522907392293799693588659327783045799780996967896781926020016856210234684811658259027081667856933198255229155651720669803466796875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanP6) = N3.frac (41424097522907392293799693588659327783045799780996967896781926020016856210234684811658259027081667856933198255229155651720669803466796875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (41424097522907392293799693588659327783045799780996967896781926020016856210234684811658259027081667856933198255229155651720669803466796875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (41424097522907392293799693588659327783045799780996967896781926020016856210234684811658259027081667856933198255229155651720669803466796875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanP6) / (13 : Rat)) = N3.frac (41424097522907392293799693588659327783045799780996967896781926020016856210234684811658259027081667856933198255229155651720669803466796875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((54848617991599375168178047696408799563934142585984188668583978864971221812140479216148798130565587102712583839524731834092881795 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (41424097522907392293799693588659327783045799780996967896781926020016856210234684811658259027081667856933198255229155651720669803466796875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanH0) - ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanP6) / (13 : Rat))) = N3.frac (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((54848617991599375168178047696408799563934142585984188668583978864971221812140479216148798130565587102712583839524731834092881795 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (41424097522907392293799693588659327783045799780996967896781926020016856210234684811658259027081667856933198255229155651720669803466796875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (53875177248960682975544396378198651407824591896812328654830170835439784617545655534427003529519564496571027477627933261122959386556663450734253047612935 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanH0) + ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanP6) / (13 : Rat))) = N3.frac (53875177248960682975544396378198651407824591896812328654830170835439784617545655534427003529519564496571027477627933261122959386556663450734253047612935) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((129145553261 : Int) * 274877906944 - (32286388315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G036082P04AtanUp - q11EdgeS004G036082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((53875177248960682975544396378198651407824591896812328654830170835439784617545655534427003529519564496571027477627933261122959386556663450734253047612935 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanH0) + ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P04AtanUp - q11EdgeS004G036082P04AtanDown)) = N3.frac (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082P04AtanSeries.lo = N3.frac (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5df5d53361a8f57
  have hBridge52 : q11EdgeS004G036082P04AtanSeries.hi = N3.frac (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58fb07f9806b3e4e
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanH0) - ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanP6) / (13 : Rat))) = q11EdgeS004G036082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanH0) + ((q11EdgeS004G036082P04AtanDown * q11EdgeS004G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P04AtanUp - q11EdgeS004G036082P04AtanDown)) = q11EdgeS004G036082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6d5c0a1b6fd3b5ff : q11EdgeS004G036082P04AtanShifted.lo = N3.frac (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2c1faf2d94515a7 : q11EdgeS004G036082P04AtanShifted.hi = N3.frac (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanShifted_exact : atanS q11EdgeS004G036082P04AtanReduced = q11EdgeS004G036082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P04AtanReduced q11EdgeS004G036082P04AtanRatio q11EdgeS004G036082P04AtanIndex q11EdgeS004G036082P04AtanSeries q11EdgeS004G036082P04AtanShifted
    q11EdgeS004G036082P04AtanIndex_exact q11EdgeS004G036082P04AtanRatio_exact q11EdgeS004G036082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P04AtanSeries.lo = N3.frac (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5df5d53361a8f57
  have hBridge9 : q11EdgeS004G036082P04AtanSeries.hi = N3.frac (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58fb07f9806b3e4e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (53875177248903269176377646732479445032510710068505027176333709037934844868081912171719618256370606149559492285978223848341211776823378602386648067144185 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G036082P04AtanSeries.lo) = N3.frac (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (53875177249379760739843860216724018331681425999211813776009821933364645110628431812610274050559286427827366419204695472780613914364869097202873171510791 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G036082P04AtanSeries.hi) = N3.frac (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P04AtanShifted.lo = N3.frac (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d5c0a1b6fd3b5ff
  have hBridge21 : q11EdgeS004G036082P04AtanShifted.hi = N3.frac (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2c1faf2d94515a7
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G036082P04AtanSeries.lo) = q11EdgeS004G036082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G036082P04AtanSeries.hi) = q11EdgeS004G036082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3d6c4224504dbf27 : q11EdgeS004G036082P04AtanPositive.lo = N3.frac (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75b00dff6c49ffc6 : q11EdgeS004G036082P04AtanPositive.hi = N3.frac (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P04AtanPositive_exact : atanP q11EdgeS004G036082P04AtanMagnitude = q11EdgeS004G036082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P04AtanMagnitude q11EdgeS004G036082P04AtanReduced q11EdgeS004G036082P04AtanShifted q11EdgeS004G036082P04AtanPositive
    q11EdgeS004G036082P04AtanReduced_exact q11EdgeS004G036082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P04AtanMagnitude = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hInt5 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (12625733900813093 : Int) * 1 ≤ (1 : Int) * 13272696875000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646962974186907 rfl
  have hBridge8 : q11EdgeS004G036082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P04AtanShifted.lo = N3.frac (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d5c0a1b6fd3b5ff
  have hBridge10 : q11EdgeS004G036082P04AtanShifted.hi = N3.frac (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2c1faf2d94515a7
  have hBridge11 : q11EdgeS004G036082P04AtanPositive.lo = N3.frac (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d6c4224504dbf27
  have hBridge12 : q11EdgeS004G036082P04AtanPositive.hi = N3.frac (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75b00dff6c49ffc6
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G036082P04AtanShifted.lo = q11EdgeS004G036082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G036082P04AtanShifted.hi = q11EdgeS004G036082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G036082P04AtanValue_exact : atanI q11EdgeS004G036082P04AtanArgument = q11EdgeS004G036082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P04AtanArgument q11EdgeS004G036082P04AtanMagnitude q11EdgeS004G036082P04AtanPositive q11EdgeS004G036082P04AtanValue
    q11EdgeS004G036082P04AtanMagnitude_exact q11EdgeS004G036082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P04AtanArgument = N3.frac (12625733900813093) (13272696875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt7 : (0 : Int) * 13272696875000000 ≤ (12625733900813093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12625733900813093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P04AtanPositive.lo = N3.frac (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d6c4224504dbf27
  have hBridge10 : q11EdgeS004G036082P04AtanPositive.hi = N3.frac (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75b00dff6c49ffc6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (836093467455 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179310335248407442972064209398794895994840150129362806980252410595003675449763881858049268808690316641112771402100418133527908071029633454521083251087047090407898873856 rfl
  have hInt13 : (167078104537377327476903651384138156130459692826860527011632007171452060952808788088988380863289577082023765264953199248030571574628970278490412156956259631889303861581 : Int) * 1099511627776 < ((836093467455 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40407107640629854000723364376256941883981105083674107848576847602378933886386653076824463085833114360284735023467958941980613904710274063638043276912952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P04AtanPositive.lo) = N3.frac (836093467455) 1099511627776 := root129_rdn_cert (836093467455 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((836093467457 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 209411701427526164508601196039484154412091563212238983225956005841673885689872236240635512074690250305126885970736302966176460305781690915026736548381888578199522115583 rfl
  have hInt17 : (167078104537604536360154362042704728150318907293253179576437685848268205435685388629806506172338805294813116942760308712108923988253201649386218446745971058877677831859 : Int) * 1099511627776 ≤ (836093467457 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10305741461511132464186377735567683466729692000797931602873252355708723646278298694238219819833180696270620454832074109332061669958216603132389979618111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS004G036082P04AtanPositive.hi) = N3.frac (836093467457) 1099511627776 := root129_rup_cert (836093467457 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P04AtanValue.lo = N3.frac (836093467455) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G036082P04AtanValue.hi = N3.frac (836093467457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (836093467455 : Int) * 1099511627776 = (836093467455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P04AtanPositive.lo) = q11EdgeS004G036082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (836093467457 : Int) * 1099511627776 = (836093467457 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P04AtanPositive.hi) = q11EdgeS004G036082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P04 : EV := ⟨⟨((36624777197 : Rat) / 274877906944), ((18312388599 : Rat) / 137438953472)⟩, ⟨((372104243957 : Rat) / 1099511627776), ((186052121979 : Rat) / 549755813888)⟩, ⟨((836093467455 : Rat) / 1099511627776), ((836093467457 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G036082P04AtU_exact : edge q11EdgeS004G036082P04U q11EdgeS004G036082Y = q11EdgeS004G036082P04 := by
  refine q11Edge082_exact q11EdgeS004G036082P04U q11EdgeS004G036082Y q11EdgeS004G036082P04LogArgument q11EdgeS004G036082P04AtanArgument q11EdgeS004G036082P04LogValue q11EdgeS004G036082P04AtanValue q11EdgeS004G036082P04
    q11EdgeS004G036082P04LogArgument_exact q11EdgeS004G036082P04AtanArgument_exact q11EdgeS004G036082P04LogValue_exact q11EdgeS004G036082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P04U = N3.frac (12625733900813093) (13059213144222500) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt17 : 0 < (13059213144222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13059213144222499 rfl
  have hInt18 : (0 : Int) * 13059213144222500 ≤ (12625733900813093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12625733900813093 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P04LogValue.lo = N3.frac (372104243957) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082P04LogValue.hi = N3.frac (186052121979) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (372104243957 : Int) * (1099511627776 : Int) = (372104243957 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.lo) = N3.frac (372104243957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (186052121979 : Int) * (549755813888 : Int) = (186052121979 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.hi) = N3.frac (186052121979) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P04AtanValue.lo = N3.frac (836093467455) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G036082P04AtanValue.hi = N3.frac (836093467457) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((372104243957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727407383819 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.lo) - (1 : Rat)) = N3.frac (-727407383819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12625733900813093 : Int) * (-727407383819 : Int) * (14358756701677816024924160000 : Int) = (-9184052065585309616031542167 : Int) * 13059213144222500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9184052065585309616031542167) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (836093467455 : Int) * (358968917541945400623104 : Int) = (277430378817447317578125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.lo) = N3.frac (277430378817447317578125) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9184052065585309616031542167 : Int) * 358968917541945400623104 + (277430378817447317578125 : Int) * 14358756701677816024924160000) * (14358756701677816024924160000 : Int) = (1913163087112583087093457833 : Int) * 14358756701677816024924160000 * 358968917541945400623104 := rfl
  have hBridge57 : ((q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.lo)) = N3.frac (1913163087112583087093457833) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((186052121979 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-363703691909 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.hi) - (1 : Rat)) = N3.frac (-363703691909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (74014209802462969200640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12625733900813093 : Int) * (-363703691909 : Int) * (74014209802462969200640000 : Int) = (-47340474564807648876962521 : Int) * 13059213144222500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.hi) - (1 : Rat))) = N3.frac (-47340474564807648876962521) (74014209802462969200640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (836093467457 : Int) * (358968917541945400623104 : Int) = (277430378818110952421875 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.hi) = N3.frac (277430378818110952421875) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (74014209802462969200640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-47340474564807648876962521 : Int) * 358968917541945400623104 + (277430378818110952421875 : Int) * 74014209802462969200640000) * (7179378350838908012462080000 : Int) = (956581543575877107372135463 : Int) * 74014209802462969200640000 * 358968917541945400623104 := rfl
  have hBridge77 : ((q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.hi)) = N3.frac (956581543575877107372135463) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14358756701677816024924160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (146499108788 : Int) * 14358756701677816024924160000 ≤ (1913163087112583087093457833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12591085900560763312729489408 rfl
  have hInt80 : (1913163087112583087093457833 : Int) * 1099511627776 < ((146499108788 : Int)+1) * 14358756701677816024924160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1767670801117052712194670591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.lo))) = N3.frac (146499108788) 1099511627776 := root129_rdn_cert (146499108788 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7179378350838908012462080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((146499108792 : Int)-1) * 7179378350838908012462080000 < (956581543575877107372135463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6291963060347151026160140287 rfl
  have hInt84 : (956581543575877107372135463 : Int) * 1099511627776 ≤ (146499108792 : Int) * 7179378350838908012462080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 887415290491756986301939712 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.hi))) = N3.frac (146499108792) 1099511627776 := root129_rup_cert (146499108792 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P04.g.lo = N3.frac (36624777197) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (146499108788 : Int) * 274877906944 = (36624777197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.lo))) = q11EdgeS004G036082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P04.g.hi = N3.frac (18312388599) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (146499108792 : Int) * 137438953472 = (18312388599 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P04AtanValue.hi))) = q11EdgeS004G036082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P04.l.lo = N3.frac (372104243957) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372104243957 : Int) * 1099511627776 = (372104243957 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.lo) = q11EdgeS004G036082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P04.l.hi = N3.frac (186052121979) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (186052121979 : Int) * 549755813888 = (186052121979 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P04LogValue.hi) = q11EdgeS004G036082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P04.a.lo = N3.frac (836093467455) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836093467455 : Int) * 1099511627776 = (836093467455 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G036082P04AtanValue.lo = q11EdgeS004G036082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P04.a.hi = N3.frac (836093467457) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836093467457 : Int) * 1099511627776 = (836093467457 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G036082P04AtanValue.hi = q11EdgeS004G036082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P04_exact : edge (q11EdgeS004G036082X - pinnedEdge 4) q11EdgeS004G036082Y = q11EdgeS004G036082P04 := by
  rw [q11EdgeS004G036082P04U_exact]
  exact q11EdgeS004G036082P04AtU_exact

end Li2Lean.P0.Q11Data
end
