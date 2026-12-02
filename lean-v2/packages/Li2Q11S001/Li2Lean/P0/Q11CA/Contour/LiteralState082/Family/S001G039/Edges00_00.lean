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
def q11EdgeS001G039082P00U : Rat := ((10774541721200410964439 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082P00LogArgument : Rat := ((116579404472464587067430370273705370122584721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082P00AtanArgument : Rat := ((1197171302355601218271 : Rat) / 77670971950000000000)
theorem q11EdgeS001G039082P00U_exact : q11EdgeS001G039082X - pinnedEdge 0 = q11EdgeS001G039082P00U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (8 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (10774541721200410964439 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 0) = N3.frac (10774541721200410964439) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P00U = N3.frac (10774541721200410964439) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10774541721200410964439 : Int) * 5018636378809567805000 = (10774541721200410964439 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 0) = q11EdgeS001G039082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P00LogArgument_exact : q11EdgeS001G039082P00U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P00LogArgument := by
  have hBridge1 : q11EdgeS001G039082P00U = N3.frac (10774541721200410964439) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10774541721200410964439 : Int) * (10774541721200410964439 : Int) * (25186711102710811757916620610892518025000000 : Int) = (116090749301888314436427870273705370122584721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082P00U * q11EdgeS001G039082P00U) = N3.frac (116090749301888314436427870273705370122584721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00U ^ 2) = (q11EdgeS001G039082P00U * q11EdgeS001G039082P00U) := pow_two q11EdgeS001G039082P00U
  have hBridge8 : (q11EdgeS001G039082P00U ^ 2) = N3.frac (116090749301888314436427870273705370122584721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116090749301888314436427870273705370122584721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (116579404472464587067430370273705370122584721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P00U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (116579404472464587067430370273705370122584721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P00LogArgument = N3.frac (116579404472464587067430370273705370122584721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116579404472464587067430370273705370122584721 : Int) * 25186711102710811757916620610892518025000000 = (116579404472464587067430370273705370122584721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082P00U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P00AtanArgument_exact : q11EdgeS001G039082P00U / q11EdgeS001G039082Y = q11EdgeS001G039082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P00U = N3.frac (10774541721200410964439) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (77670971950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10774541721200410964439 : Int) * 1003727275761913561 * (77670971950000000000 : Int) = (1197171302355601218271 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P00U / q11EdgeS001G039082Y) = N3.frac (1197171302355601218271) (77670971950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P00AtanArgument = N3.frac (1197171302355601218271) (77670971950000000000) := rfl
  have hInt10 : (77670971950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77670971950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1197171302355601218271 : Int) * 77670971950000000000 = (1197171302355601218271 : Int) * 77670971950000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P00U / q11EdgeS001G039082Y) = q11EdgeS001G039082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P00LogK : Int := 2
def q11EdgeS001G039082P00LogDown : Rat := ((636150995727 : Rat) / 549755813888)
def q11EdgeS001G039082P00LogUp : Rat := ((1272301991455 : Rat) / 1099511627776)
def q11EdgeS001G039082P00LogY : Rat := ((86395181839 : Rat) / 1185906809615)
theorem q11EdgeS001G039082P00LogK_exact : logRed q11EdgeS001G039082P00LogArgument = q11EdgeS001G039082P00LogK := by
  have hBridge1 : q11EdgeS001G039082P00LogArgument = N3.frac (116579404472464587067430370273705370122584721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8913749920939110737433079303845839737205681 : Int) * 116579404472464587067430370273705370122584721 + (-41258251351750188328613584761578345311357589 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P00LogArgument.num = (116579404472464587067430370273705370122584721 : Int) ∧ q11EdgeS001G039082P00LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (8913749920939110737433079303845839737205681) (-41258251351750188328613584761578345311357589) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116579404472464587067430370273705370122584721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116579404472464587067430370273705370122584721 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116579404472464587067430370273705370122584721 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116579404472464587067430370273705370122584721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (116579404472464587067430370273705370122584721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P00LogArgument / pow2z (2 : Int)) = N3.frac (116579404472464587067430370273705370122584721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100746844410843247031666482443570072100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100746844410843247031666482443570072099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116579404472464587067430370273705370122584721 : Int) * 3 ≤ (4 : Int) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53249164225979226924374818953164178032245837 rfl
  have hBridge42 : (q11EdgeS001G039082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100746844410843247031666482443570072100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100746844410843247031666482443570072099999999 rfl
  have hInt45 : (2 : Int) * 100746844410843247031666482443570072100000000 ≤ (116579404472464587067430370273705370122584721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148244524595707267138958145933975966167754163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116579404472464587067430370273705370122584721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G039082P00LogDown_exact : rdn (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK) = q11EdgeS001G039082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogArgument = N3.frac (116579404472464587067430370273705370122584721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116579404472464587067430370273705370122584721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (116579404472464587067430370273705370122584721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK) = N3.frac (116579404472464587067430370273705370122584721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100746844410843247031666482443570072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272301991454 : Int) * 100746844410843247031666482443570072100000000 ≤ (116579404472464587067430370273705370122584721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54080147209104879882863244291319413776810496 rfl
  have hInt18 : (116579404472464587067430370273705370122584721 : Int) * 1099511627776 < ((1272301991454 : Int)+1) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46666697201738367148803238152250658323189503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK)) = N3.frac (1272301991454) 1099511627776 := root129_rdn_cert (1272301991454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P00LogDown = N3.frac (636150995727) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272301991454 : Int) * 549755813888 = (636150995727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK)) = q11EdgeS001G039082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P00LogUp_exact : rup (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK) = q11EdgeS001G039082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogArgument = N3.frac (116579404472464587067430370273705370122584721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116579404472464587067430370273705370122584721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (116579404472464587067430370273705370122584721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK) = N3.frac (116579404472464587067430370273705370122584721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100746844410843247031666482443570072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272301991455 : Int)-1) * 100746844410843247031666482443570072100000000 < (116579404472464587067430370273705370122584721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54080147209104879882863244291319413776810495 rfl
  have hInt18 : (116579404472464587067430370273705370122584721 : Int) * 1099511627776 ≤ (1272301991455 : Int) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46666697201738367148803238152250658323189504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK)) = N3.frac (1272301991455) 1099511627776 := root129_rup_cert (1272301991455 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P00LogUp = N3.frac (1272301991455) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272301991455 : Int) * 1099511627776 = (1272301991455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P00LogArgument / pow2z q11EdgeS001G039082P00LogK)) = q11EdgeS001G039082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P00LogY_exact : logCoordinate q11EdgeS001G039082P00LogDown = q11EdgeS001G039082P00LogY := by
  have hBridge1 : q11EdgeS001G039082P00LogDown = N3.frac (636150995727) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((636150995727 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (86395181839 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P00LogDown - (1 : Rat)) = N3.frac (86395181839) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((636150995727 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1185906809615 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P00LogDown + (1 : Rat)) = N3.frac (1185906809615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86395181839 : Int) * 549755813888 * (1185906809615 : Int) = (86395181839 : Int) * 549755813888 * (1185906809615 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P00LogDown - (1 : Rat)) / (q11EdgeS001G039082P00LogDown + (1 : Rat))) = N3.frac (86395181839) (1185906809615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P00LogDown = ((q11EdgeS001G039082P00LogDown - (1 : Rat)) / (q11EdgeS001G039082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P00LogDown = N3.frac (86395181839) (1185906809615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt23 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86395181839 : Int) * 1185906809615 = (86395181839 : Int) * 1185906809615 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P00LogDown = q11EdgeS001G039082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P00LogH0 : Rat := ((3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188 : Rat) / 3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125)
def q11EdgeS001G039082P00LogH1 : Rat := ((906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303 : Rat) / 2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125)
def q11EdgeS001G039082P00LogH2 : Rat := ((387005101532951413880083675184977562939531404443590723077578795121677030368 : Rat) / 1927687413154111671777228897728678777564306286292365006307501819119213703125)
def q11EdgeS001G039082P00LogH3 : Rat := ((196622969388524924545422266303335265321444024814383 : Rat) / 1370678138110756398312285149193347447764489215883125)
def q11EdgeS001G039082P00LogH4 : Rat := ((15537301719008451299727764 : Rat) / 139231121148031557788374275)
def q11EdgeS001G039082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P00LogP1 : Rat := ((7464127444993875421921 : Rat) / 1406374961091227856448225)
def q11EdgeS001G039082P00LogP2 : Rat := ((55713198515110798762343018954146645767330241 : Rat) / 1977890531184352667117294587580587947712105650625)
def q11EdgeS001G039082P00LogP3 : Rat := ((415850414085030540423539937331445148842057488173746276071617612961 : Rat) / 2781655718837101979476520775943259419284713255833138537240262365251390625)
def q11EdgeS001G039082P00LogP4 : Rat := ((3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081 : Rat) / 3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625)
def q11EdgeS001G039082P00LogP5 : Rat := ((23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601 : Rat) / 5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625)
def q11EdgeS001G039082P00LogP6 : Rat := ((172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521 : Rat) / 7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625)
theorem q11EdgeS001G039082P00LogH6_exact : hsum (q11EdgeS001G039082P00LogY ^ 2) 6 0 = q11EdgeS001G039082P00LogH6 := by
  have hBridge1 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt2 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge6 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge8 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P00LogH5_exact : hsum (q11EdgeS001G039082P00LogY ^ 2) 5 1 = q11EdgeS001G039082P00LogH5 := by
  have hBridge1 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt2 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge6 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge8 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7464127444993875421921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1406374961091227856448225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH6)) = q11EdgeS001G039082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 5 0 q11EdgeS001G039082P00LogH6 q11EdgeS001G039082P00LogH5 q11EdgeS001G039082P00LogH6_exact hBridge32
theorem q11EdgeS001G039082P00LogH4_exact : hsum (q11EdgeS001G039082P00LogY ^ 2) 4 2 = q11EdgeS001G039082P00LogH4 := by
  have hBridge1 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt2 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge6 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge8 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogH4 = N3.frac (15537301719008451299727764) (139231121148031557788374275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15470124572003506420930475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7464127444993875421921 : Int) * (1 : Int) * (15470124572003506420930475 : Int) = (7464127444993875421921 : Int) * 1406374961091227856448225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH5) = N3.frac (7464127444993875421921) (15470124572003506420930475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15470124572003506420930475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139231121148031557788374275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15470124572003506420930475 + (7464127444993875421921 : Int) * 9) * (139231121148031557788374275 : Int) = (15537301719008451299727764 : Int) * 9 * 15470124572003506420930475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH5)) = N3.frac (15537301719008451299727764) (139231121148031557788374275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139231121148031557788374275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139231121148031557788374275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15537301719008451299727764 : Int) * 139231121148031557788374275 = (15537301719008451299727764 : Int) * 139231121148031557788374275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH5)) = q11EdgeS001G039082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 4 1 q11EdgeS001G039082P00LogH5 q11EdgeS001G039082P00LogH4 q11EdgeS001G039082P00LogH5_exact hBridge32
theorem q11EdgeS001G039082P00LogH3_exact : hsum (q11EdgeS001G039082P00LogY ^ 2) 3 3 = q11EdgeS001G039082P00LogH3 := by
  have hBridge1 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt2 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge6 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge8 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogH3 = N3.frac (196622969388524924545422266303335265321444024814383) (1370678138110756398312285149193347447764489215883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P00LogH4 = N3.frac (15537301719008451299727764) (139231121148031557788374275) := rfl
  have hInt19 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139231121148031557788374275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195811162587250914044612164170478206823498459411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7464127444993875421921 : Int) * (15537301719008451299727764 : Int) * (195811162587250914044612164170478206823498459411875 : Int) = (115972400182001500115728876122436928277937914644 : Int) * 1406374961091227856448225 * 139231121148031557788374275 := rfl
  have hBridge23 : ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH4) = N3.frac (115972400182001500115728876122436928277937914644) (195811162587250914044612164170478206823498459411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195811162587250914044612164170478206823498459411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1370678138110756398312285149193347447764489215883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195811162587250914044612164170478206823498459411875 + (115972400182001500115728876122436928277937914644 : Int) * 7) * (1370678138110756398312285149193347447764489215883125 : Int) = (196622969388524924545422266303335265321444024814383 : Int) * 7 * 195811162587250914044612164170478206823498459411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH4)) = N3.frac (196622969388524924545422266303335265321444024814383) (1370678138110756398312285149193347447764489215883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1370678138110756398312285149193347447764489215883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1370678138110756398312285149193347447764489215883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196622969388524924545422266303335265321444024814383 : Int) * 1370678138110756398312285149193347447764489215883125 = (196622969388524924545422266303335265321444024814383 : Int) * 1370678138110756398312285149193347447764489215883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH4)) = q11EdgeS001G039082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 3 2 q11EdgeS001G039082P00LogH4 q11EdgeS001G039082P00LogH3 q11EdgeS001G039082P00LogH4_exact hBridge32
theorem q11EdgeS001G039082P00LogH2_exact : hsum (q11EdgeS001G039082P00LogY ^ 2) 2 4 = q11EdgeS001G039082P00LogH2 := by
  have hBridge1 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt2 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge6 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge8 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogH2 = N3.frac (387005101532951413880083675184977562939531404443590723077578795121677030368) (1927687413154111671777228897728678777564306286292365006307501819119213703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P00LogH3 = N3.frac (196622969388524924545422266303335265321444024814383) (1370678138110756398312285149193347447764489215883125) := rfl
  have hInt19 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1370678138110756398312285149193347447764489215883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7464127444993875421921 : Int) * (196622969388524924545422266303335265321444024814383 : Int) * (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) = (1467618902129079524637895639241807426670147185117721816078431297834289743 : Int) * 1406374961091227856448225 * 1370678138110756398312285149193347447764489215883125 := rfl
  have hBridge23 : ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH3) = N3.frac (1467618902129079524637895639241807426670147185117721816078431297834289743) (1927687413154111671777228897728678777564306286292365006307501819119213703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1927687413154111671777228897728678777564306286292365006307501819119213703125 + (1467618902129079524637895639241807426670147185117721816078431297834289743 : Int) * 5) * (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) = (387005101532951413880083675184977562939531404443590723077578795121677030368 : Int) * 5 * 1927687413154111671777228897728678777564306286292365006307501819119213703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH3)) = N3.frac (387005101532951413880083675184977562939531404443590723077578795121677030368) (1927687413154111671777228897728678777564306286292365006307501819119213703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387005101532951413880083675184977562939531404443590723077578795121677030368 : Int) * 1927687413154111671777228897728678777564306286292365006307501819119213703125 = (387005101532951413880083675184977562939531404443590723077578795121677030368 : Int) * 1927687413154111671777228897728678777564306286292365006307501819119213703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH3)) = q11EdgeS001G039082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 2 3 q11EdgeS001G039082P00LogH3 q11EdgeS001G039082P00LogH2 q11EdgeS001G039082P00LogH3_exact hBridge32
theorem q11EdgeS001G039082P00LogH1_exact : hsum (q11EdgeS001G039082P00LogY ^ 2) 1 5 = q11EdgeS001G039082P00LogH1 := by
  have hBridge1 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt2 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge6 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge8 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogH1 = N3.frac (906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303) (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P00LogH2 = N3.frac (387005101532951413880083675184977562939531404443590723077578795121677030368) (1927687413154111671777228897728678777564306286292365006307501819119213703125) := rfl
  have hInt19 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1927687413154111671777228897728678777564306286292365006307501819119213703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7464127444993875421921 : Int) * (387005101532951413880083675184977562939531404443590723077578795121677030368 : Int) * (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) = (2888655399704743977232576615319034462434447561494714173628563449883132938290889794482090329896928 : Int) * 1406374961091227856448225 * 1927687413154111671777228897728678777564306286292365006307501819119213703125 := rfl
  have hBridge23 : ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH2) = N3.frac (2888655399704743977232576615319034462434447561494714173628563449883132938290889794482090329896928) (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 + (2888655399704743977232576615319034462434447561494714173628563449883132938290889794482090329896928 : Int) * 3) * (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) = (906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303 : Int) * 3 * 2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH2)) = N3.frac (906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303) (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303 : Int) * 2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 = (906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303 : Int) * 2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH2)) = q11EdgeS001G039082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 1 4 q11EdgeS001G039082P00LogH2 q11EdgeS001G039082P00LogH1 q11EdgeS001G039082P00LogH2_exact hBridge32
theorem q11EdgeS001G039082P00LogH0_exact : hsum (q11EdgeS001G039082P00LogY ^ 2) 0 6 = q11EdgeS001G039082P00LogH0 := by
  have hBridge1 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt2 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge6 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge8 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P00LogH0 = N3.frac (3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188) (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P00LogH1 = N3.frac (906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303) (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125) := rfl
  have hInt19 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7464127444993875421921 : Int) * (906572425623259237307105439246338237936403776111764474187966383029705932508161933308356694357631303 : Int) * (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) = (6766772122969238129928735531150028000569901800424371814399127031756787720878396518351109108138949832555635183335281993063 : Int) * 1406374961091227856448225 * 2711051310670663479989618587893057610421907985650809280043013458739468398709613130541623812083203125 := rfl
  have hBridge23 : ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH1) = N3.frac (6766772122969238129928735531150028000569901800424371814399127031756787720878396518351109108138949832555635183335281993063) (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 + (6766772122969238129928735531150028000569901800424371814399127031756787720878396518351109108138949832555635183335281993063 : Int) * 1) * (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) = (3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188 : Int) * 1 * 3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH1)) = N3.frac (3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188) (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188 : Int) * 3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 = (3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188 : Int) * 3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P00LogY ^ 2) * q11EdgeS001G039082P00LogH1)) = q11EdgeS001G039082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 0 5 q11EdgeS001G039082P00LogH1 q11EdgeS001G039082P00LogH0 q11EdgeS001G039082P00LogH1_exact hBridge32
theorem q11EdgeS001G039082P00LogP0_exact : (q11EdgeS001G039082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P00LogP0 := by
  have hBridge1 : q11EdgeS001G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P00LogP1_exact : (q11EdgeS001G039082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P00LogP1 := by
  have hBridge1 : q11EdgeS001G039082P00LogP1 = N3.frac (7464127444993875421921) (1406374961091227856448225) := rfl
  have hBridge2 : q11EdgeS001G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt4 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge8 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge10 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7464127444993875421921 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1 * 1406374961091227856448225 := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogP0 * (q11EdgeS001G039082P00LogY ^ 2)) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7464127444993875421921 : Int) * 1406374961091227856448225 = (7464127444993875421921 : Int) * 1406374961091227856448225 := rfl
  have hBridge19 : (q11EdgeS001G039082P00LogP0 * (q11EdgeS001G039082P00LogY ^ 2)) = q11EdgeS001G039082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 0 q11EdgeS001G039082P00LogP0 q11EdgeS001G039082P00LogP1 q11EdgeS001G039082P00LogP0_exact hBridge19
theorem q11EdgeS001G039082P00LogP2_exact : (q11EdgeS001G039082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P00LogP2 := by
  have hBridge1 : q11EdgeS001G039082P00LogP2 = N3.frac (55713198515110798762343018954146645767330241) (1977890531184352667117294587580587947712105650625) := rfl
  have hBridge2 : q11EdgeS001G039082P00LogP1 = N3.frac (7464127444993875421921) (1406374961091227856448225) := rfl
  have hBridge3 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt4 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge8 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge10 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge9.trans hBridge8
  have hInt11 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1977890531184352667117294587580587947712105650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7464127444993875421921 : Int) * (7464127444993875421921 : Int) * (1977890531184352667117294587580587947712105650625 : Int) = (55713198515110798762343018954146645767330241 : Int) * 1406374961091227856448225 * 1406374961091227856448225 := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogP1 * (q11EdgeS001G039082P00LogY ^ 2)) = N3.frac (55713198515110798762343018954146645767330241) (1977890531184352667117294587580587947712105650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1977890531184352667117294587580587947712105650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1977890531184352667117294587580587947712105650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55713198515110798762343018954146645767330241 : Int) * 1977890531184352667117294587580587947712105650625 = (55713198515110798762343018954146645767330241 : Int) * 1977890531184352667117294587580587947712105650625 := rfl
  have hBridge19 : (q11EdgeS001G039082P00LogP1 * (q11EdgeS001G039082P00LogY ^ 2)) = q11EdgeS001G039082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 1 q11EdgeS001G039082P00LogP1 q11EdgeS001G039082P00LogP2 q11EdgeS001G039082P00LogP1_exact hBridge19
theorem q11EdgeS001G039082P00LogP3_exact : (q11EdgeS001G039082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P00LogP3 := by
  have hBridge1 : q11EdgeS001G039082P00LogP3 = N3.frac (415850414085030540423539937331445148842057488173746276071617612961) (2781655718837101979476520775943259419284713255833138537240262365251390625) := rfl
  have hBridge2 : q11EdgeS001G039082P00LogP2 = N3.frac (55713198515110798762343018954146645767330241) (1977890531184352667117294587580587947712105650625) := rfl
  have hBridge3 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt4 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge8 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge10 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge9.trans hBridge8
  have hInt11 : (1977890531184352667117294587580587947712105650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2781655718837101979476520775943259419284713255833138537240262365251390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55713198515110798762343018954146645767330241 : Int) * (7464127444993875421921 : Int) * (2781655718837101979476520775943259419284713255833138537240262365251390625 : Int) = (415850414085030540423539937331445148842057488173746276071617612961 : Int) * 1977890531184352667117294587580587947712105650625 * 1406374961091227856448225 := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogP2 * (q11EdgeS001G039082P00LogY ^ 2)) = N3.frac (415850414085030540423539937331445148842057488173746276071617612961) (2781655718837101979476520775943259419284713255833138537240262365251390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2781655718837101979476520775943259419284713255833138537240262365251390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2781655718837101979476520775943259419284713255833138537240262365251390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (415850414085030540423539937331445148842057488173746276071617612961 : Int) * 2781655718837101979476520775943259419284713255833138537240262365251390625 = (415850414085030540423539937331445148842057488173746276071617612961 : Int) * 2781655718837101979476520775943259419284713255833138537240262365251390625 := rfl
  have hBridge19 : (q11EdgeS001G039082P00LogP2 * (q11EdgeS001G039082P00LogY ^ 2)) = q11EdgeS001G039082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 2 q11EdgeS001G039082P00LogP2 q11EdgeS001G039082P00LogP3 q11EdgeS001G039082P00LogP2_exact hBridge19
theorem q11EdgeS001G039082P00LogP4_exact : (q11EdgeS001G039082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P00LogP4 := by
  have hBridge1 : q11EdgeS001G039082P00LogP4 = N3.frac (3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081) (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625) := rfl
  have hBridge2 : q11EdgeS001G039082P00LogP3 = N3.frac (415850414085030540423539937331445148842057488173746276071617612961) (2781655718837101979476520775943259419284713255833138537240262365251390625) := rfl
  have hBridge3 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt4 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge8 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge10 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge9.trans hBridge8
  have hInt11 : (2781655718837101979476520775943259419284713255833138537240262365251390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415850414085030540423539937331445148842057488173746276071617612961 : Int) * (7464127444993875421921 : Int) * (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 : Int) = (3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081 : Int) * 2781655718837101979476520775943259419284713255833138537240262365251390625 * 1406374961091227856448225 := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogP3 * (q11EdgeS001G039082P00LogY ^ 2)) = N3.frac (3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081) (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081 : Int) * 3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 = (3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081 : Int) * 3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 := rfl
  have hBridge19 : (q11EdgeS001G039082P00LogP3 * (q11EdgeS001G039082P00LogY ^ 2)) = q11EdgeS001G039082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 3 q11EdgeS001G039082P00LogP3 q11EdgeS001G039082P00LogP4 q11EdgeS001G039082P00LogP3_exact hBridge19
theorem q11EdgeS001G039082P00LogP5_exact : (q11EdgeS001G039082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P00LogP5 := by
  have hBridge1 : q11EdgeS001G039082P00LogP5 = N3.frac (23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601) (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625) := rfl
  have hBridge2 : q11EdgeS001G039082P00LogP4 = N3.frac (3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081) (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625) := rfl
  have hBridge3 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt4 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge8 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge10 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge9.trans hBridge8
  have hInt11 : (3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3103960488784144112108278119399296260908350065029433550167381082261851703178588753118081 : Int) * (7464127444993875421921 : Int) * (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 : Int) = (23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601 : Int) * 3912050953348720750345769968099650231489044712338830129932198353159406058744030491402054562890625 * 1406374961091227856448225 := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogP4 * (q11EdgeS001G039082P00LogY ^ 2)) = N3.frac (23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601) (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601 : Int) * 5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 = (23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601 : Int) * 5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 := rfl
  have hBridge19 : (q11EdgeS001G039082P00LogP4 * (q11EdgeS001G039082P00LogY ^ 2)) = q11EdgeS001G039082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 4 q11EdgeS001G039082P00LogP4 q11EdgeS001G039082P00LogP5 q11EdgeS001G039082P00LogP4_exact hBridge19
theorem q11EdgeS001G039082P00LogP6_exact : (q11EdgeS001G039082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P00LogP6 := by
  have hBridge1 : q11EdgeS001G039082P00LogP6 = N3.frac (172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521) (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625) := rfl
  have hBridge2 : q11EdgeS001G039082P00LogP5 = N3.frac (23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601) (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625) := rfl
  have hBridge3 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hInt4 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge8 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge10 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge9.trans hBridge8
  have hInt11 : (5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23168356672510334299654866028309478856087388075526143749171795986673347685258037815837761318533542058208853601 : Int) * (7464127444993875421921 : Int) * (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 : Int) = (172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521 : Int) * 5501810507302707987457661828362603049606698458162893404373005676058811938763622639145878056414953720416839787701650390625 * 1406374961091227856448225 := rfl
  have hBridge15 : (q11EdgeS001G039082P00LogP5 * (q11EdgeS001G039082P00LogY ^ 2)) = N3.frac (172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521) (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521 : Int) * 7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 = (172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521 : Int) * 7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 := rfl
  have hBridge19 : (q11EdgeS001G039082P00LogP5 * (q11EdgeS001G039082P00LogY ^ 2)) = q11EdgeS001G039082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00LogY ^ 2) 5 q11EdgeS001G039082P00LogP5 q11EdgeS001G039082P00LogP6 q11EdgeS001G039082P00LogP5_exact hBridge19
def q11EdgeS001G039082P00LogPositive : QI := ⟨((842366702669 : Rat) / 549755813888), ((421183351335 : Rat) / 274877906944)⟩
theorem q11EdgeS001G039082P00LogPositive_exact : logPos q11EdgeS001G039082P00LogArgument q11EdgeS001G039082P00LogK = q11EdgeS001G039082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P00LogArgument q11EdgeS001G039082P00LogK q11EdgeS001G039082P00LogDown q11EdgeS001G039082P00LogUp q11EdgeS001G039082P00LogY q11EdgeS001G039082P00LogH0 q11EdgeS001G039082P00LogP6 q11EdgeS001G039082P00LogPositive
    q11EdgeS001G039082P00LogDown_exact q11EdgeS001G039082P00LogUp_exact q11EdgeS001G039082P00LogY_exact q11EdgeS001G039082P00LogH0_exact q11EdgeS001G039082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P00LogDown = N3.frac (636150995727) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G039082P00LogUp = N3.frac (1272301991455) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082P00LogY = N3.frac (86395181839) (1185906809615) := rfl
  have hBridge7 : q11EdgeS001G039082P00LogH0 = N3.frac (3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188) (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125) := rfl
  have hBridge8 : q11EdgeS001G039082P00LogP6 = N3.frac (172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521) (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (636150995727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636150995726 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1185906809615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185906809614 rfl
  have hInt15 : (0 : Int) * 1185906809615 ≤ (86395181839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86395181839 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G039082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86395181839 : Int) * (3819521453683745873438088382586433941378011933307309501044892060540513461284068885446444602203701878081425608060579002696188 : Int) * (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 : Int) = (329988250528968841134349525922108361499914807214396945010625810072525057114064417791947642103428843875790573856744867065562433532129732 : Int) * 1185906809615 * 3812754681560776635308159647055283913377442031506885129230492933508756673563190488928093493095562928248869972877243720703125 := rfl
  have hBridge21 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0) = N3.frac (329988250528968841134349525922108361499914807214396945010625810072525057114064417791947642103428843875790573856744867065562433532129732) (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (329988250528968841134349525922108361499914807214396945010625810072525057114064417791947642103428843875790573856744867065562433532129732 : Int) * (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 : Int) = (659976501057937682268699051844216722999829614428793890021251620145050114228128835583895284206857687751581147713489734131124867064259464 : Int) * 1 * 4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) = N3.frac (659976501057937682268699051844216722999829614428793890021251620145050114228128835583895284206857687751581147713489734131124867064259464) (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9176082655514388809706578524214909883433859603177680424697988792125917866909780202376653778715374108512781409020453469539226481456541745172060957132568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86395181839 : Int) * (172931566894691366882775829374350300073626412625270515560492665027671808251456702206675813155160165437746567037095248958231595187521 : Int) * (9176082655514388809706578524214909883433859603177680424697988792125917866909780202376653778715374108512781409020453469539226481456541745172060957132568359375 : Int) = (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119 : Int) * 1185906809615 * 7737608538139154540220705050340238224801872349250107838708911967567543502362790589579570890316001222123382426261601199212223887265853496337890625 := rfl
  have hBridge31 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) = N3.frac (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119) (9176082655514388809706578524214909883433859603177680424697988792125917866909780202376653778715374108512781409020453469539226481456541745172060957132568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1185906809615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (86395181839 : Int) * (86395181839 : Int) * (1406374961091227856448225 : Int) = (7464127444993875421921 : Int) * 1185906809615 * 1185906809615 := rfl
  have hBridge36 : (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) = N3.frac (7464127444993875421921) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G039082P00LogY ^ 2) = (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogY) := pow_two q11EdgeS001G039082P00LogY
  have hBridge38 : (q11EdgeS001G039082P00LogY ^ 2) = N3.frac (7464127444993875421921) (1406374961091227856448225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1406374961091227856448225 - (7464127444993875421921 : Int) * 1) * (1406374961091227856448225 : Int) = (1398910833646233981026304 : Int) * 1 * 1406374961091227856448225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2)) = N3.frac (1398910833646233981026304) (1406374961091227856448225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9176082655514388809706578524214909883433859603177680424697988792125917866909780202376653778715374108512781409020453469539226481456541745172060957132568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1406374961091227856448225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9127381951732366363945262934636456790938916482574929018709631459861192882659763001120478532917259488906812747285624670511794684614627371158968729600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1398910833646233981026304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119 : Int) * 1406374961091227856448225 * (9127381951732366363945262934636456790938916482574929018709631459861192882659763001120478532917259488906812747285624670511794684614627371158968729600000000000 : Int) = (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119 : Int) * 9176082655514388809706578524214909883433859603177680424697988792125917866909780202376653778715374108512781409020453469539226481456541745172060957132568359375 * (1398910833646233981026304 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))) = N3.frac (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119) (9127381951732366363945262934636456790938916482574929018709631459861192882659763001120478532917259488906812747285624670511794684614627371158968729600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9127381951732366363945262934636456790938916482574929018709631459861192882659763001120478532917259488906812747285624670511794684614627371158968729600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119 : Int) * (4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 : Int) = (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119 : Int) * 1 * 9127381951732366363945262934636456790938916482574929018709631459861192882659763001120478532917259488906812747285624670511794684614627371158968729600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2)))) = N3.frac (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119) (4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G039082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G039082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G039082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G039082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1272301991455 : Int) * 549755813888 - (636150995727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G039082P00LogUp - q11EdgeS001G039082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272301991454 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (636150995727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1272301991454 : Int) = (1 : Int) * 1099511627776 * (636150995727 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G039082P00LogUp - q11EdgeS001G039082P00LogDown) / q11EdgeS001G039082P00LogDown) = N3.frac (1) (1272301991454) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1054212615425088315035677868950510759353444853737404301660962433613967777947202626629415270551943470968736872311489649444112286072989461368860888268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((659976501057937682268699051844216722999829614428793890021251620145050114228128835583895284206857687751581147713489734131124867064259464 : Int) * 4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 - (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119 : Int) * 4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875) * (1054212615425088315035677868950510759353444853737404301660962433613967777947202626629415270551943470968736872311489649444112286072989461368860888268800000000000 : Int) = (153874712880310586426266778382367150737105062019878985034416324049209379638408550280959937173286580278256847693546991255955373795816240084988600812327293701687 : Int) * 4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 * 4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) = N3.frac (153874712880310586426266778382367150737105062019878985034416324049209379638408550280959937173286580278256847693546991255955373795816240084988600812327293701687) (1054212615425088315035677868950510759353444853737404301660962433613967777947202626629415270551943470968736872311489649444112286072989461368860888268800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G039082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1054212615425088315035677868950510759353444853737404301660962433613967777947202626629415270551943470968736872311489649444112286072989461368860888268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((153874712880310586426266778382367150737105062019878985034416324049209379638408550280959937173286580278256847693546991255955373795816240084988600812327293701687 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1054212615425088315035677868950510759353444853737404301660962433613967777947202626629415270551943470968736872311489649444112286072989461368860888268800000000000) * (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 : Int) = (15774645674468382210284589980270380576130554274802461918441616201758556262385946750643874849145761875459238481909862352333331588963483504571688842077039595416917606783 : Int) * 1054212615425088315035677868950510759353444853737404301660962433613967777947202626629415270551943470968736872311489649444112286072989461368860888268800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) + ((q11EdgeS001G039082P00LogK : Rat) * L2.lo)) = N3.frac (15774645674468382210284589980270380576130554274802461918441616201758556262385946750643874849145761875459238481909862352333331588963483504571688842077039595416917606783) (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((659976501057937682268699051844216722999829614428793890021251620145050114228128835583895284206857687751581147713489734131124867064259464 : Int) * 4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 + (14940454167570053205620880375871031777345169006913491558414042799491421840698542423781029437263250814163437693567847492109393982100914098631119 : Int) * 4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875) * (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 : Int) = (30774942576063497783218439149389629516767742887312023700499503616461873385236383063570067979977273422771372663084626952833960428271518925001666286928172255733 : Int) * 4521571740254395888299933969416416175241474298893934454512020854751171954410663246825227335541400062552084548263823682853835093310546875 * 4563690975866183181972631467318228395469458241287464509354815729930596441329881500560239266458629744453406373642812335255897342307313685579484364800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) = N3.frac (30774942576063497783218439149389629516767742887312023700499503616461873385236383063570067979977273422771372663084626952833960428271518925001666286928172255733) (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272301991454 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((30774942576063497783218439149389629516767742887312023700499503616461873385236383063570067979977273422771372663084626952833960428271518925001666286928172255733 : Int) * 1272301991454 + (1 : Int) * 210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000) * (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 : Int) = (30774942576229215140026208212305768912501954912299224016374268224076992141161940394871326233620226188500785200451782642915411575345801571819338028368172255733 : Int) * 210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 * 1272301991454 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) + ((q11EdgeS001G039082P00LogUp - q11EdgeS001G039082P00LogDown) / q11EdgeS001G039082P00LogDown)) = N3.frac (30774942576229215140026208212305768912501954912299224016374268224076992141161940394871326233620226188500785200451782642915411575345801571819338028368172255733) (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G039082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((30774942576229215140026208212305768912501954912299224016374268224076992141161940394871326233620226188500785200451782642915411575345801571819338028368172255733 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000) * (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 : Int) = (15774645674476541285245260760641590248547312754094631416158041072643813974014101795181224747101904023091132123021344861127854614603481034581418470022933604203203952257 : Int) * 210842523085017663007135573790102151870688970747480860332192486722793555589440525325883054110388694193747374462297929888822457214597892273772177653760000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) + ((q11EdgeS001G039082P00LogUp - q11EdgeS001G039082P00LogDown) / q11EdgeS001G039082P00LogDown)) + ((q11EdgeS001G039082P00LogK : Rat) * L2.hi)) = N3.frac (15774645674476541285245260760641590248547312754094631416158041072643813974014101795181224747101904023091132123021344861127854614603481034581418470022933604203203952257) (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684733405338 : Int) * 10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 ≤ (15774645674468382210284589980270380576130554274802461918441616201758556262385946750643874849145761875459238481909862352333331588963483504571688842077039595416917606783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5340754922106398800621889439054910671227882979994644925260756131536612287998661890994853683772111233075863115880143702560788389753251993215692496059547202450628804608 rfl
  have hInt114 : (15774645674468382210284589980270380576130554274802461918441616201758556262385946750643874849145761875459238481909862352333331588963483504571688842077039595416917606783 : Int) * 1099511627776 < ((1684733405338 : Int)+1) * 10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4954290150404229275898402249914920963083101919784693958147080134224791793516988759683029817711711725603207902786747405291870653928285715464589615940452797549371195391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) + ((q11EdgeS001G039082P00LogK : Rat) * L2.lo))) = N3.frac (1684733405338) 1099511627776 := root129_rdn_cert (1684733405338 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684733405340 : Int)-1) * 10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 < (15774645674476541285245260760641590248547312754094631416158041072643813974014101795181224747101904023091132123021344861127854614603481034581418470022933604203203952257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4016707640749303630890534195230922464900570804897930680113256499304764457450374371342318382272169266186479226431500029654397739688946624980191240235293020610659090431 rfl
  have hInt118 : (15774645674476541285245260760641590248547312754094631416158041072643813974014101795181224747101904023091132123021344861127854614603481034581418470022933604203203952257 : Int) * 1099511627776 ≤ (1684733405340 : Int) * 10295045072510628076520291688969831634310984899779338883407836265761404081515650650677883501483822958679071018666891107852659043681537708680282112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6278337431761324445629757493738909169410414094881408203294579766456639624065276279335565119211653692492591792235391078198261303992591083700090871764706979389340909568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) + ((q11EdgeS001G039082P00LogUp - q11EdgeS001G039082P00LogDown) / q11EdgeS001G039082P00LogDown)) + ((q11EdgeS001G039082P00LogK : Rat) * L2.hi))) = N3.frac (1684733405340) 1099511627776 := root129_rup_cert (1684733405340 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G039082P00LogPositive.lo = N3.frac (842366702669) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G039082P00LogPositive.hi = N3.frac (421183351335) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684733405338 : Int) * 549755813888 = (842366702669 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) + ((q11EdgeS001G039082P00LogK : Rat) * L2.lo))) = q11EdgeS001G039082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684733405340 : Int) * 274877906944 = (421183351335 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P00LogY * q11EdgeS001G039082P00LogP6) / ((1 : Rat) - (q11EdgeS001G039082P00LogY ^ 2))))) + ((q11EdgeS001G039082P00LogUp - q11EdgeS001G039082P00LogDown) / q11EdgeS001G039082P00LogDown)) + ((q11EdgeS001G039082P00LogK : Rat) * L2.hi))) = q11EdgeS001G039082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G039082P00LogValue : QI := ⟨((842366702669 : Rat) / 549755813888), ((421183351335 : Rat) / 274877906944)⟩
theorem q11EdgeS001G039082P00LogValue_exact : logI q11EdgeS001G039082P00LogArgument = q11EdgeS001G039082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P00LogArgument q11EdgeS001G039082P00LogK q11EdgeS001G039082P00LogPositive q11EdgeS001G039082P00LogValue q11EdgeS001G039082P00LogK_exact q11EdgeS001G039082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P00LogArgument = N3.frac (116579404472464587067430370273705370122584721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (116579404472464587067430370273705370122584721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116579404472464587067430370273705370122584720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P00LogPositive.lo = N3.frac (842366702669) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G039082P00LogPositive.hi = N3.frac (421183351335) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G039082P00LogValue.lo = N3.frac (842366702669) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G039082P00LogValue.hi = N3.frac (421183351335) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (842366702669 : Int) * 549755813888 = (842366702669 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G039082P00LogPositive.lo = q11EdgeS001G039082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421183351335 : Int) * 274877906944 = (421183351335 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G039082P00LogPositive.hi = q11EdgeS001G039082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P00AtanMagnitude : Rat := ((1197171302355601218271 : Rat) / 77670971950000000000)
def q11EdgeS001G039082P00AtanReduced : Rat := ((77670971950000000000 : Rat) / 1197171302355601218271)
def q11EdgeS001G039082P00AtanRatio : Rat := ((77670971950000000000 : Rat) / 1197171302355601218271)
def q11EdgeS001G039082P00AtanDown : Rat := ((71334934801 : Rat) / 1099511627776)
def q11EdgeS001G039082P00AtanUp : Rat := ((35667467401 : Rat) / 549755813888)
def q11EdgeS001G039082P00AtanIndex : Nat := 0
theorem q11EdgeS001G039082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P00AtanArgument = q11EdgeS001G039082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P00AtanArgument = N3.frac (1197171302355601218271) (77670971950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (77670971950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77670971949999999999 rfl
  have hInt5 : (0 : Int) * 77670971950000000000 ≤ (1197171302355601218271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197171302355601218271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P00AtanMagnitude = N3.frac (1197171302355601218271) (77670971950000000000) := rfl
  have hInt8 : (77670971950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77670971950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1197171302355601218271 : Int) * 77670971950000000000 = (1197171302355601218271 : Int) * 77670971950000000000 := rfl
  have hBridge11 : q11EdgeS001G039082P00AtanArgument = q11EdgeS001G039082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P00AtanMagnitude = q11EdgeS001G039082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P00AtanMagnitude = N3.frac (1197171302355601218271) (77670971950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (77670971950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77670971949999999999 rfl
  have hInt5 : (1 : Int) * 77670971950000000000 < (1197171302355601218271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1119500330405601218270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (77670971950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 77670971950000000000 * (1197171302355601218271 : Int) = (77670971950000000000 : Int) * 1 * (1197171302355601218271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P00AtanMagnitude) = N3.frac (77670971950000000000) (1197171302355601218271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P00AtanReduced = N3.frac (77670971950000000000) (1197171302355601218271) := rfl
  have hInt14 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (77670971950000000000 : Int) * 1197171302355601218271 = (77670971950000000000 : Int) * 1197171302355601218271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P00AtanMagnitude) = q11EdgeS001G039082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P00AtanIndex_exact : atIdx q11EdgeS001G039082P00AtanReduced = q11EdgeS001G039082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P00AtanReduced = N3.frac (77670971950000000000) (1197171302355601218271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1197171302355601218271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197171302355601218270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (77670971950000000000 : Int) * 8 < (1 : Int) * 1197171302355601218271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575803526755601218270 rfl
  have hBridge13 : q11EdgeS001G039082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P00AtanIndex]
theorem q11EdgeS001G039082P00AtanRatio_exact : (q11EdgeS001G039082P00AtanReduced - (q11EdgeS001G039082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P00AtanReduced * ((q11EdgeS001G039082P00AtanIndex : Rat) / 4)) = q11EdgeS001G039082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P00AtanReduced = N3.frac (77670971950000000000) (1197171302355601218271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((77670971950000000000 : Int) * 1 - (0 : Int) * 1197171302355601218271) * (1197171302355601218271 : Int) = (77670971950000000000 : Int) * 1197171302355601218271 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P00AtanReduced - ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (77670971950000000000) (1197171302355601218271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77670971950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1197171302355601218271 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P00AtanReduced * ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P00AtanReduced * ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (77670971950000000000 : Int) * 1 * (1197171302355601218271 : Int) = (77670971950000000000 : Int) * 1197171302355601218271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P00AtanReduced - ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P00AtanReduced * ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77670971950000000000) (1197171302355601218271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P00AtanRatio = N3.frac (77670971950000000000) (1197171302355601218271) := rfl
  have hInt35 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1197171302355601218271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (77670971950000000000 : Int) * 1197171302355601218271 = (77670971950000000000 : Int) * 1197171302355601218271 := rfl
  have hBridge38 : ((q11EdgeS001G039082P00AtanReduced - ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P00AtanReduced * ((q11EdgeS001G039082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P00AtanDown_exact : rdn q11EdgeS001G039082P00AtanRatio = q11EdgeS001G039082P00AtanDown := by
  have hBridge1 : q11EdgeS001G039082P00AtanRatio = N3.frac (77670971950000000000) (1197171302355601218271) := rfl
  have hInt2 : 0 < (1197171302355601218271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71334934801 : Int) * 1197171302355601218271 ≤ (77670971950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 523466260682045050929 rfl
  have hInt4 : (77670971950000000000 : Int) * 1099511627776 < ((71334934801 : Int)+1) * 1197171302355601218271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673705041673556167341 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P00AtanRatio) = N3.frac (71334934801) 1099511627776 := root129_rdn_cert (71334934801 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71334934801 : Int) * 1099511627776 = (71334934801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P00AtanRatio) = q11EdgeS001G039082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P00AtanUp_exact : rup q11EdgeS001G039082P00AtanRatio = q11EdgeS001G039082P00AtanUp := by
  have hBridge1 : q11EdgeS001G039082P00AtanRatio = N3.frac (77670971950000000000) (1197171302355601218271) := rfl
  have hInt2 : 0 < (1197171302355601218271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71334934802 : Int)-1) * 1197171302355601218271 < (77670971950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523466260682045050928 rfl
  have hInt4 : (77670971950000000000 : Int) * 1099511627776 ≤ (71334934802 : Int) * 1197171302355601218271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673705041673556167342 rfl
  have hBridge5 : (rup q11EdgeS001G039082P00AtanRatio) = N3.frac (71334934802) 1099511627776 := root129_rup_cert (71334934802 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P00AtanUp = N3.frac (35667467401) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71334934802 : Int) * 549755813888 = (35667467401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P00AtanRatio) = q11EdgeS001G039082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P00AtanH0 : Rat := ((8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G039082P00AtanH1 : Rat := ((2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G039082P00AtanH2 : Rat := ((1220755660285531206913506704729066118664477111845527409964108287125800477093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G039082P00AtanH3 : Rat := ((144216602692574442305674171834958834554762707969535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G039082P00AtanH4 : Rat := ((13252385959453354633581527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P00AtanP1 : Rat := ((5088672923062920909601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082P00AtanP2 : Rat := ((25894592117913731786958237908311017213979201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082P00AtanP3 : Rat := ((131769109764186141483984806826298189437553946054587663179615208801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082P00AtanP4 : Rat := ((670529900953119965545077127276019964934380320726853226426213539550894400101932460598401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082P00AtanP5 : Rat := ((3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082P00AtanP6 : Rat := ((17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082P00AtanH6_exact : hsum (-q11EdgeS001G039082P00AtanDown ^ 2) 6 0 = q11EdgeS001G039082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge8 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (-5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P00AtanH5_exact : hsum (-q11EdgeS001G039082P00AtanDown ^ 2) 5 1 = q11EdgeS001G039082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge8 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (-5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5088672923062920909601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH6)) = q11EdgeS001G039082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P00AtanDown ^ 2) 5 0 q11EdgeS001G039082P00AtanH6 q11EdgeS001G039082P00AtanH5 q11EdgeS001G039082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d0d90a0840ab89a : q11EdgeS001G039082P00AtanH4 = N3.frac (13252385959453354633581527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanH4_exact : hsum (-q11EdgeS001G039082P00AtanDown ^ 2) 4 2 = q11EdgeS001G039082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge8 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (-5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P00AtanH4 = N3.frac (13252385959453354633581527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d0d90a0840ab89a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5088672923062920909601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5088672923062920909601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH5) = N3.frac (-5088672923062920909601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5088672923062920909601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252385959453354633581527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH5)) = N3.frac (13252385959453354633581527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252385959453354633581527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252385959453354633581527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH5)) = q11EdgeS001G039082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P00AtanDown ^ 2) 4 1 q11EdgeS001G039082P00AtanH5 q11EdgeS001G039082P00AtanH4 q11EdgeS001G039082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ee633ff3b6c59e3 : q11EdgeS001G039082P00AtanH3 = N3.frac (144216602692574442305674171834958834554762707969535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanH3_exact : hsum (-q11EdgeS001G039082P00AtanDown ^ 2) 3 3 = q11EdgeS001G039082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge8 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (-5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P00AtanH3 = N3.frac (144216602692574442305674171834958834554762707969535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ee633ff3b6c59e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P00AtanH4 = N3.frac (13252385959453354633581527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d0d90a0840ab89a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5088672923062920909601 : Int) * (13252385959453354633581527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-67437057597849513784375229136169198739230540727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH4) = N3.frac (-67437057597849513784375229136169198739230540727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-67437057597849513784375229136169198739230540727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144216602692574442305674171834958834554762707969535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH4)) = N3.frac (144216602692574442305674171834958834554762707969535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144216602692574442305674171834958834554762707969535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144216602692574442305674171834958834554762707969535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH4)) = q11EdgeS001G039082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P00AtanDown ^ 2) 3 2 q11EdgeS001G039082P00AtanH4 q11EdgeS001G039082P00AtanH3 q11EdgeS001G039082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b5778259ed0124e : q11EdgeS001G039082P00AtanH2 = N3.frac (1220755660285531206913506704729066118664477111845527409964108287125800477093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanH2_exact : hsum (-q11EdgeS001G039082P00AtanDown ^ 2) 2 4 = q11EdgeS001G039082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge8 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (-5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P00AtanH2 = N3.frac (1220755660285531206913506704729066118664477111845527409964108287125800477093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b5778259ed0124e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P00AtanH3 = N3.frac (144216602692574442305674171834958834554762707969535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ee633ff3b6c59e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5088672923062920909601 : Int) * (144216602692574442305674171834958834554762707969535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-733871121177826697543692657155282560793845737855305602832962073997005535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH3) = N3.frac (-733871121177826697543692657155282560793845737855305602832962073997005535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-733871121177826697543692657155282560793845737855305602832962073997005535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220755660285531206913506704729066118664477111845527409964108287125800477093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH3)) = N3.frac (1220755660285531206913506704729066118664477111845527409964108287125800477093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220755660285531206913506704729066118664477111845527409964108287125800477093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220755660285531206913506704729066118664477111845527409964108287125800477093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH3)) = q11EdgeS001G039082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P00AtanDown ^ 2) 2 3 q11EdgeS001G039082P00AtanH3 q11EdgeS001G039082P00AtanH2 q11EdgeS001G039082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14c15b50d5c898aa : q11EdgeS001G039082P00AtanH1 = N3.frac (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanH1_exact : hsum (-q11EdgeS001G039082P00AtanDown ^ 2) 1 5 = q11EdgeS001G039082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge8 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (-5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P00AtanH1 = N3.frac (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14c15b50d5c898aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P00AtanH2 = N3.frac (1220755660285531206913506704729066118664477111845527409964108287125800477093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b5778259ed0124e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5088672923062920909601 : Int) * (1220755660285531206913506704729066118664477111845527409964108287125800477093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6212026274170780157838006946252223990718794569451217392943044238975489706672448296772931324269893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH2) = N3.frac (-6212026274170780157838006946252223990718794569451217392943044238975489706672448296772931324269893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6212026274170780157838006946252223990718794569451217392943044238975489706672448296772931324269893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH2)) = N3.frac (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH2)) = q11EdgeS001G039082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P00AtanDown ^ 2) 1 4 q11EdgeS001G039082P00AtanH2 q11EdgeS001G039082P00AtanH1 q11EdgeS001G039082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b01845a04a08b36d : q11EdgeS001G039082P00AtanH0 = N3.frac (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanH0_exact : hsum (-q11EdgeS001G039082P00AtanDown ^ 2) 0 6 = q11EdgeS001G039082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge8 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (-5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P00AtanH0 = N3.frac (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b01845a04a08b36d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P00AtanH1 = N3.frac (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14c15b50d5c898aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5088672923062920909601 : Int) * (2460853000214480365008412063679580468375404928752482731895890012795688293569967386979748279087475387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12522476029829578535101308088330716656484921598183757139677488774777477365476124284519197684672954076142044558596739490587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH1) = N3.frac (-12522476029829578535101308088330716656484921598183757139677488774777477365476124284519197684672954076142044558596739490587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12522476029829578535101308088330716656484921598183757139677488774777477365476124284519197684672954076142044558596739490587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH1)) = N3.frac (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P00AtanDown ^ 2)) * q11EdgeS001G039082P00AtanH1)) = q11EdgeS001G039082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P00AtanDown ^ 2) 0 5 q11EdgeS001G039082P00AtanH1 q11EdgeS001G039082P00AtanH0 q11EdgeS001G039082P00AtanH1_exact hBridge33
theorem q11EdgeS001G039082P00AtanP0_exact : (q11EdgeS001G039082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a154625c6019dece : q11EdgeS001G039082P00AtanP1 = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanP1_exact : (q11EdgeS001G039082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P00AtanP1 = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a154625c6019dece
  have hBridge2 : q11EdgeS001G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge10 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5088672923062920909601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00AtanP0 * (q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5088672923062920909601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5088672923062920909601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P00AtanP0 * (q11EdgeS001G039082P00AtanDown ^ 2)) = q11EdgeS001G039082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00AtanDown ^ 2) 0 q11EdgeS001G039082P00AtanP0 q11EdgeS001G039082P00AtanP1 q11EdgeS001G039082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8268e364b973a2cb : q11EdgeS001G039082P00AtanP2 = N3.frac (25894592117913731786958237908311017213979201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanP2_exact : (q11EdgeS001G039082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P00AtanP2 = N3.frac (25894592117913731786958237908311017213979201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8268e364b973a2cb
  have hBridge2 : q11EdgeS001G039082P00AtanP1 = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a154625c6019dece
  have hBridge3 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge10 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5088672923062920909601 : Int) * (5088672923062920909601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25894592117913731786958237908311017213979201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00AtanP1 * (q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (25894592117913731786958237908311017213979201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25894592117913731786958237908311017213979201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25894592117913731786958237908311017213979201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P00AtanP1 * (q11EdgeS001G039082P00AtanDown ^ 2)) = q11EdgeS001G039082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00AtanDown ^ 2) 1 q11EdgeS001G039082P00AtanP1 q11EdgeS001G039082P00AtanP2 q11EdgeS001G039082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0efcf96618ee3f06 : q11EdgeS001G039082P00AtanP3 = N3.frac (131769109764186141483984806826298189437553946054587663179615208801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanP3_exact : (q11EdgeS001G039082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P00AtanP3 = N3.frac (131769109764186141483984806826298189437553946054587663179615208801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0efcf96618ee3f06
  have hBridge2 : q11EdgeS001G039082P00AtanP2 = N3.frac (25894592117913731786958237908311017213979201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8268e364b973a2cb
  have hBridge3 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge10 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25894592117913731786958237908311017213979201 : Int) * (5088672923062920909601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (131769109764186141483984806826298189437553946054587663179615208801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00AtanP2 * (q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (131769109764186141483984806826298189437553946054587663179615208801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131769109764186141483984806826298189437553946054587663179615208801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (131769109764186141483984806826298189437553946054587663179615208801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P00AtanP2 * (q11EdgeS001G039082P00AtanDown ^ 2)) = q11EdgeS001G039082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00AtanDown ^ 2) 2 q11EdgeS001G039082P00AtanP2 q11EdgeS001G039082P00AtanP3 q11EdgeS001G039082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4b567eb8ac7bb9c : q11EdgeS001G039082P00AtanP4 = N3.frac (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanP4_exact : (q11EdgeS001G039082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P00AtanP4 = N3.frac (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4b567eb8ac7bb9c
  have hBridge2 : q11EdgeS001G039082P00AtanP3 = N3.frac (131769109764186141483984806826298189437553946054587663179615208801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0efcf96618ee3f06
  have hBridge3 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge10 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131769109764186141483984806826298189437553946054587663179615208801 : Int) * (5088672923062920909601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00AtanP3 * (q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P00AtanP3 * (q11EdgeS001G039082P00AtanDown ^ 2)) = q11EdgeS001G039082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00AtanDown ^ 2) 3 q11EdgeS001G039082P00AtanP3 q11EdgeS001G039082P00AtanP4 q11EdgeS001G039082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4c9346248b0cddc4 : q11EdgeS001G039082P00AtanP5 = N3.frac (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanP5_exact : (q11EdgeS001G039082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P00AtanP5 = N3.frac (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c9346248b0cddc4
  have hBridge2 : q11EdgeS001G039082P00AtanP4 = N3.frac (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4b567eb8ac7bb9c
  have hBridge3 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge10 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (670529900953119965545077127276019964934380320726853226426213539550894400101932460598401 : Int) * (5088672923062920909601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00AtanP4 * (q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P00AtanP4 * (q11EdgeS001G039082P00AtanDown ^ 2)) = q11EdgeS001G039082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00AtanDown ^ 2) 4 q11EdgeS001G039082P00AtanP4 q11EdgeS001G039082P00AtanP5 q11EdgeS001G039082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01ab12dfa6f6b798 : q11EdgeS001G039082P00AtanP6 = N3.frac (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanP6_exact : (q11EdgeS001G039082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P00AtanP6 = N3.frac (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01ab12dfa6f6b798
  have hBridge2 : q11EdgeS001G039082P00AtanP5 = N3.frac (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c9346248b0cddc4
  have hBridge3 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71334934801 : Int) * (71334934801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5088672923062920909601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P00AtanDown ^ 2) = (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanDown) := pow_two q11EdgeS001G039082P00AtanDown
  have hBridge10 : (q11EdgeS001G039082P00AtanDown ^ 2) = N3.frac (5088672923062920909601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3412107351084203812322565658607077575384897833455501026367668614601784880649836216909358363334842483686148001 : Int) * (5088672923062920909601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P00AtanP5 * (q11EdgeS001G039082P00AtanDown ^ 2)) = N3.frac (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P00AtanP5 * (q11EdgeS001G039082P00AtanDown ^ 2)) = q11EdgeS001G039082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P00AtanDown ^ 2) 5 q11EdgeS001G039082P00AtanP5 q11EdgeS001G039082P00AtanP6 q11EdgeS001G039082P00AtanP5_exact hBridge19
def q11EdgeS001G039082P00AtanSeries : QI := ⟨((770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Rat) / (3465 * 2 ^ 520)), ((770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G039082P00AtanShifted : QI := ⟨((770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Rat) / (3465 * 2 ^ 520)), ((770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G039082P00AtanPositive : QI := ⟨((341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639 : Rat) / (66089630126953125 * 2 ^ 520)), ((341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G039082P00AtanValue : QI := ⟨((827936864125 : Rat) / 549755813888), ((413968432063 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_8cdf2607053cff5f : q11EdgeS001G039082P00AtanSeries.lo = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b6966cd64c15b68 : q11EdgeS001G039082P00AtanSeries.hi = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanSeries_exact : atser q11EdgeS001G039082P00AtanRatio = q11EdgeS001G039082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P00AtanRatio q11EdgeS001G039082P00AtanDown q11EdgeS001G039082P00AtanUp q11EdgeS001G039082P00AtanH0 q11EdgeS001G039082P00AtanP6 q11EdgeS001G039082P00AtanSeries
    q11EdgeS001G039082P00AtanDown_exact q11EdgeS001G039082P00AtanUp_exact q11EdgeS001G039082P00AtanH0_exact q11EdgeS001G039082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P00AtanDown = N3.frac (71334934801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P00AtanUp = N3.frac (35667467401) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082P00AtanH0 = N3.frac (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b01845a04a08b36d
  have hBridge7 : q11EdgeS001G039082P00AtanP6 = N3.frac (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01ab12dfa6f6b798
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71334934801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71334934801 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (71334934801 : Int) * (8934973351541308684622658622902105427895945650555075714818557181638566532922878615107201951431004631849262446326973325057253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (637375741480871707875772424152002136104585489594585855576200246097077457973154165969909424830870684062896144668672404070625322347161653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanH0) = N3.frac (637375741480871707875772424152002136104585489594585855576200246097077457973154165969909424830870684062896144668672404070625322347161653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71334934801 : Int) * (17363098288046135530965690366257705277679223863925959017635338655297267943922092016460023567545218494394075499668867358626827857601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1238595484321125795781447038844947216347121034925441582414414892169185622053109758217698400013761580916900759769550150117161850111417847272401 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanP6) = N3.frac (1238595484321125795781447038844947216347121034925441582414414892169185622053109758217698400013761580916900759769550150117161850111417847272401) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1238595484321125795781447038844947216347121034925441582414414892169185622053109758217698400013761580916900759769550150117161850111417847272401 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (95276575717009676598572849141919016642086233455803198647262684013014278619469981401361415385673967762838519982273088470550911547032142097877 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanP6) / (13 : Rat)) = N3.frac (95276575717009676598572849141919016642086233455803198647262684013014278619469981401361415385673967762838519982273088470550911547032142097877) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((637375741480871707875772424152002136104585489594585855576200246097077457973154165969909424830870684062896144668672404070625322347161653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (95276575717009676598572849141919016642086233455803198647262684013014278619469981401361415385673967762838519982273088470550911547032142097877 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanH0) - ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanP6) / (13 : Rat))) = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((637375741480871707875772424152002136104585489594585855576200246097077457973154165969909424830870684062896144668672404070625322347161653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (95276575717009676598572849141919016642086233455803198647262684013014278619469981401361415385673967762838519982273088470550911547032142097877 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (770539990672245158375106953791755335784311950171204565794770185763823744616455811998819327399359288877711176801573325603541761485000037292024933128066218612733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanH0) + ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanP6) / (13 : Rat))) = N3.frac (770539990672245158375106953791755335784311950171204565794770185763823744616455811998819327399359288877711176801573325603541761485000037292024933128066218612733) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35667467401 : Int) * 1099511627776 - (71334934801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082P00AtanUp - q11EdgeS001G039082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((770539990672245158375106953791755335784311950171204565794770185763823744616455811998819327399359288877711176801573325603541761485000037292024933128066218612733 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanH0) + ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P00AtanUp - q11EdgeS001G039082P00AtanDown)) = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P00AtanSeries.lo = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cdf2607053cff5f
  have hBridge52 : q11EdgeS001G039082P00AtanSeries.hi = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b6966cd64c15b68
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanH0) - ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanP6) / (13 : Rat))) = q11EdgeS001G039082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanH0) + ((q11EdgeS001G039082P00AtanDown * q11EdgeS001G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P00AtanUp - q11EdgeS001G039082P00AtanDown)) = q11EdgeS001G039082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_599be6d58cd25bc7 : q11EdgeS001G039082P00AtanShifted.lo = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfe672b3bdf66094 : q11EdgeS001G039082P00AtanShifted.hi = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanShifted_exact : atanS q11EdgeS001G039082P00AtanReduced = q11EdgeS001G039082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P00AtanReduced q11EdgeS001G039082P00AtanRatio q11EdgeS001G039082P00AtanIndex q11EdgeS001G039082P00AtanSeries q11EdgeS001G039082P00AtanShifted
    q11EdgeS001G039082P00AtanIndex_exact q11EdgeS001G039082P00AtanRatio_exact q11EdgeS001G039082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P00AtanSeries.lo = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cdf2607053cff5f
  have hBridge5 : q11EdgeS001G039082P00AtanSeries.hi = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b6966cd64c15b68
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P00AtanSeries.lo) = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P00AtanSeries.hi) = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P00AtanShifted.lo = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_599be6d58cd25bc7
  have hBridge17 : q11EdgeS001G039082P00AtanShifted.hi = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfe672b3bdf66094
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P00AtanSeries.lo) = q11EdgeS001G039082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P00AtanSeries.hi) = q11EdgeS001G039082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_992a197a3bc00a96 : q11EdgeS001G039082P00AtanPositive.lo = N3.frac (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab8264001509094c : q11EdgeS001G039082P00AtanPositive.hi = N3.frac (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P00AtanPositive_exact : atanP q11EdgeS001G039082P00AtanMagnitude = q11EdgeS001G039082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P00AtanMagnitude q11EdgeS001G039082P00AtanReduced q11EdgeS001G039082P00AtanShifted q11EdgeS001G039082P00AtanPositive
    q11EdgeS001G039082P00AtanReduced_exact q11EdgeS001G039082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P00AtanMagnitude = N3.frac (1197171302355601218271) (77670971950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (77670971950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77670971949999999999 rfl
  have hInt7 : (1 : Int) * 77670971950000000000 < (1197171302355601218271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1119500330405601218270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P00AtanShifted.lo = N3.frac (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_599be6d58cd25bc7
  have hBridge24 : q11EdgeS001G039082P00AtanShifted.hi = N3.frac (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfe672b3bdf66094
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (770539990683062017101951866873492570185545271420623458359104310801550723481557725073829815273076149524826176481642125919877435433332764527753667036652514072573 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P00AtanShifted.hi) = N3.frac (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (770539990672244498108437234914696507674467396672419236137172337047657119086055601809868494472388177443102554080976729132598284332496936374207912195321480325123 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P00AtanShifted.lo) = N3.frac (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P00AtanPositive.lo = N3.frac (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_992a197a3bc00a96
  have hBridge46 : q11EdgeS001G039082P00AtanPositive.hi = N3.frac (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab8264001509094c
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P00AtanShifted.hi) = q11EdgeS001G039082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P00AtanShifted.lo) = q11EdgeS001G039082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P00AtanValue_exact : atanI q11EdgeS001G039082P00AtanArgument = q11EdgeS001G039082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P00AtanArgument q11EdgeS001G039082P00AtanMagnitude q11EdgeS001G039082P00AtanPositive q11EdgeS001G039082P00AtanValue
    q11EdgeS001G039082P00AtanMagnitude_exact q11EdgeS001G039082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P00AtanArgument = N3.frac (1197171302355601218271) (77670971950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (77670971950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77670971949999999999 rfl
  have hInt7 : (0 : Int) * 77670971950000000000 ≤ (1197171302355601218271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197171302355601218271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P00AtanPositive.lo = N3.frac (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_992a197a3bc00a96
  have hBridge10 : q11EdgeS001G039082P00AtanPositive.hi = N3.frac (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab8264001509094c
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1655873728250 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124352194998736954542543970363573313187792755157544964959991277274189814557228515162717326183292608163327565517947261603902540551340933128440913420578466732316365288441380864 rfl
  have hInt13 : (341631931075671466044070876561635057172511586254628597061405235245499981580005831754974113322923485463805853184500328102529376745467133856370184643944958545623983870184307639 : Int) * 1099511627776 < ((1655873728250 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102493774128465677049370075626579308060820538633239424951200814534872257533615431490693291214892549927228881692092651317036215327288924610154753541365290067683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P00AtanPositive.lo) = N3.frac (1655873728250) 1099511627776 := root129_rdn_cert (1655873728250 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1655873728252 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124366043041505201214534762560821838109193443057131442461345278613017875267016064269486966708854109908772045942225888004776363639512275310498867187750494340452188709084725247 rfl
  have hInt17 : (341631931075877793845832140250479308217111283184946414577093720525372589526485279367338998436198444410667793478535195329507106168956981632521695341545868335176222764076057673 : Int) * 1099511627776 ≤ (1655873728252 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102479926085697430377379283429330783139419850733652947449846813196044196823827882383923650689331048181784401267814024916162392239117582428096799774193262459547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G039082P00AtanPositive.hi) = N3.frac (1655873728252) 1099511627776 := root129_rup_cert (1655873728252 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P00AtanValue.lo = N3.frac (827936864125) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G039082P00AtanValue.hi = N3.frac (413968432063) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655873728250 : Int) * 549755813888 = (827936864125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P00AtanPositive.lo) = q11EdgeS001G039082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655873728252 : Int) * 274877906944 = (413968432063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P00AtanPositive.hi) = q11EdgeS001G039082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P00 : EV := ⟨⟨((-5022214655 : Rat) / 17179869184), ((-321421737917 : Rat) / 1099511627776)⟩, ⟨((842366702669 : Rat) / 1099511627776), ((421183351335 : Rat) / 549755813888)⟩, ⟨((827936864125 : Rat) / 549755813888), ((413968432063 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G039082P00AtU_exact : edge q11EdgeS001G039082P00U q11EdgeS001G039082Y = q11EdgeS001G039082P00 := by
  refine q11Edge082_exact q11EdgeS001G039082P00U q11EdgeS001G039082Y q11EdgeS001G039082P00LogArgument q11EdgeS001G039082P00AtanArgument q11EdgeS001G039082P00LogValue q11EdgeS001G039082P00AtanValue q11EdgeS001G039082P00
    q11EdgeS001G039082P00LogArgument_exact q11EdgeS001G039082P00AtanArgument_exact q11EdgeS001G039082P00LogValue_exact q11EdgeS001G039082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P00U = N3.frac (10774541721200410964439) (5018636378809567805000) := rfl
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
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (10774541721200410964439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10774541721200410964439 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P00LogValue.lo = N3.frac (842366702669) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G039082P00LogValue.hi = N3.frac (421183351335) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (842366702669 : Int) * (1099511627776 : Int) = (842366702669 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.lo) = N3.frac (842366702669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (421183351335 : Int) * (549755813888 : Int) = (421183351335 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.hi) = N3.frac (421183351335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P00AtanValue.lo = N3.frac (827936864125) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G039082P00AtanValue.hi = N3.frac (413968432063) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((842366702669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257144925107 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.lo) - (1 : Rat)) = N3.frac (-257144925107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10774541721200410964439 : Int) * (-257144925107 : Int) * (5518049054080758050398593351680000 : Int) = (-2770618723960326551588288295269973 : Int) * 5018636378809567805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2770618723960326551588288295269973) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (827936864125 : Int) * (4310975823500592226873901056 : Int) = (904312419606897697880859375 : Int) * 1003727275761913561 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.lo) = N3.frac (904312419606897697880859375) (4310975823500592226873901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2770618723960326551588288295269973 : Int) * 4310975823500592226873901056 + (904312419606897697880859375 : Int) * 5518049054080758050398593351680000) * (5518049054080758050398593351680000 : Int) = (-1613098826863497498300788295269973 : Int) * 5518049054080758050398593351680000 * 4310975823500592226873901056 := rfl
  have hBridge57 : ((q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.lo)) = N3.frac (-1613098826863497498300788295269973) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((421183351335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128572462553 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.hi) - (1 : Rat)) = N3.frac (-128572462553) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10774541721200410964439 : Int) * (-128572462553 : Int) * (2759024527040379025199296675840000 : Int) = (-1385309361974776004933543942152767 : Int) * 5018636378809567805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1385309361974776004933543942152767) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (413968432063 : Int) * (2155487911750296113436950528 : Int) = (452156209803994972961953125 : Int) * 1003727275761913561 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.hi) = N3.frac (452156209803994972961953125) (2155487911750296113436950528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1385309361974776004933543942152767 : Int) * 2155487911750296113436950528 + (452156209803994972961953125 : Int) * 2759024527040379025199296675840000) * (2759024527040379025199296675840000 : Int) = (-806549413425662439542243942152767 : Int) * 2759024527040379025199296675840000 * 2155487911750296113436950528 := rfl
  have hBridge77 : ((q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.hi)) = N3.frac (-806549413425662439542243942152767) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5518049054080758050398593351680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-321421737920 : Int) * 5518049054080758050398593351680000 ≤ (-1613098826863497498300788295269973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2209189676943291224087217100029952 rfl
  have hInt80 : (-1613098826863497498300788295269973 : Int) * 1099511627776 < ((-321421737920 : Int)+1) * 5518049054080758050398593351680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308859377137466826311376251650047 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.lo))) = N3.frac (-321421737920) 1099511627776 := root129_rdn_cert (-321421737920 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2759024527040379025199296675840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-321421737917 : Int)-1) * 2759024527040379025199296675840000 < (-806549413425662439542243942152767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2278513968796828707709056668663807 rfl
  have hInt84 : (-806549413425662439542243942152767 : Int) * 1099511627776 ≤ (-321421737917 : Int) * 2759024527040379025199296675840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480510558243550317490240007176192 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.hi))) = N3.frac (-321421737917) 1099511627776 := root129_rup_cert (-321421737917 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P00.g.lo = N3.frac (-5022214655) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-321421737920 : Int) * 17179869184 = (-5022214655 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.lo))) = q11EdgeS001G039082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P00.g.hi = N3.frac (-321421737917) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-321421737917 : Int) * 1099511627776 = (-321421737917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P00AtanValue.hi))) = q11EdgeS001G039082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P00.l.lo = N3.frac (842366702669) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842366702669 : Int) * 1099511627776 = (842366702669 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.lo) = q11EdgeS001G039082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P00.l.hi = N3.frac (421183351335) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (421183351335 : Int) * 549755813888 = (421183351335 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P00LogValue.hi) = q11EdgeS001G039082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P00.a.lo = N3.frac (827936864125) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (827936864125 : Int) * 549755813888 = (827936864125 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G039082P00AtanValue.lo = q11EdgeS001G039082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P00.a.hi = N3.frac (413968432063) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (413968432063 : Int) * 274877906944 = (413968432063 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G039082P00AtanValue.hi = q11EdgeS001G039082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P00_exact : edge (q11EdgeS001G039082X - pinnedEdge 0) q11EdgeS001G039082Y = q11EdgeS001G039082P00 := by
  rw [q11EdgeS001G039082P00U_exact]
  exact q11EdgeS001G039082P00AtU_exact

end Li2Lean.P0.Q11Data
end
