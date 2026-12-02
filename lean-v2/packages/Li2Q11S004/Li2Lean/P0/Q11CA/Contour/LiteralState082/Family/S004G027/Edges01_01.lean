/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G027.Coordinates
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
def q11EdgeS004G027082P01U : Rat := ((4794012707658602847863 : Rat) / 3041674204762751622500)
def q11EdgeS004G027082P01LogArgument : Rat := ((30084042084183033151357602301495253923666769 : Rat) / 9251781967919117485016582017626382506250000)
def q11EdgeS004G027082P01AtanArgument : Rat := ((4794012707658602847863 : Rat) / 2664861017575000000000)
theorem q11EdgeS004G027082P01U_exact : q11EdgeS004G027082X - pinnedEdge 1 = q11EdgeS004G027082P01U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (12 : Int) * 6083348409525503245000) * (3041674204762751622500 : Int) = (4794012707658602847863 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 1) = N3.frac (4794012707658602847863) (3041674204762751622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P01U = N3.frac (4794012707658602847863) (3041674204762751622500) := rfl
  have hInt9 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4794012707658602847863 : Int) * 3041674204762751622500 = (4794012707658602847863 : Int) * 3041674204762751622500 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 1) = q11EdgeS004G027082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P01LogArgument_exact : q11EdgeS004G027082P01U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P01LogArgument := by
  have hBridge1 : q11EdgeS004G027082P01U = N3.frac (4794012707658602847863) (3041674204762751622500) := rfl
  have hInt2 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4794012707658602847863 : Int) * (4794012707658602847863 : Int) * (9251781967919117485016582017626382506250000 : Int) = (22982557841192168692476977301495253923666769 : Int) * 3041674204762751622500 * 3041674204762751622500 := rfl
  have hBridge6 : (q11EdgeS004G027082P01U * q11EdgeS004G027082P01U) = N3.frac (22982557841192168692476977301495253923666769) (9251781967919117485016582017626382506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01U ^ 2) = (q11EdgeS004G027082P01U * q11EdgeS004G027082P01U) := pow_two q11EdgeS004G027082P01U
  have hBridge8 : (q11EdgeS004G027082P01U ^ 2) = N3.frac (22982557841192168692476977301495253923666769) (9251781967919117485016582017626382506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22982557841192168692476977301495253923666769 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 9251781967919117485016582017626382506250000) * (9251781967919117485016582017626382506250000 : Int) = (30084042084183033151357602301495253923666769 : Int) * 9251781967919117485016582017626382506250000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P01U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (30084042084183033151357602301495253923666769) (9251781967919117485016582017626382506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P01LogArgument = N3.frac (30084042084183033151357602301495253923666769) (9251781967919117485016582017626382506250000) := rfl
  have hInt23 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30084042084183033151357602301495253923666769 : Int) * 9251781967919117485016582017626382506250000 = (30084042084183033151357602301495253923666769 : Int) * 9251781967919117485016582017626382506250000 := rfl
  have hBridge26 : ((q11EdgeS004G027082P01U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P01AtanArgument_exact : q11EdgeS004G027082P01U / q11EdgeS004G027082Y = q11EdgeS004G027082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P01U = N3.frac (4794012707658602847863) (3041674204762751622500) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4794012707658602847863 : Int) * 1216669681905100649 * (2664861017575000000000 : Int) = (4794012707658602847863 : Int) * 3041674204762751622500 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P01U / q11EdgeS004G027082Y) = N3.frac (4794012707658602847863) (2664861017575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P01AtanArgument = N3.frac (4794012707658602847863) (2664861017575000000000) := rfl
  have hInt10 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4794012707658602847863 : Int) * 2664861017575000000000 = (4794012707658602847863 : Int) * 2664861017575000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P01U / q11EdgeS004G027082Y) = q11EdgeS004G027082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P01LogK : Int := 2
def q11EdgeS004G027082P01LogDown : Rat := ((893821163229 : Rat) / 1099511627776)
def q11EdgeS004G027082P01LogUp : Rat := ((446910581615 : Rat) / 549755813888)
def q11EdgeS004G027082P01LogY : Rat := ((-205690464547 : Rat) / 1993332791005)
theorem q11EdgeS004G027082P01LogK_exact : logRed q11EdgeS004G027082P01LogArgument = q11EdgeS004G027082P01LogK := by
  have hBridge1 : q11EdgeS004G027082P01LogArgument = N3.frac (30084042084183033151357602301495253923666769) (9251781967919117485016582017626382506250000) := rfl
  have hInt2 : (9251781967919117485016582017626382506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3412896845295324398239216937991973858742671 : Int) * 30084042084183033151357602301495253923666769 + (11097725030579499469348184225500632040412532 : Int) * 9251781967919117485016582017626382506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P01LogArgument.num = (30084042084183033151357602301495253923666769 : Int) ∧ q11EdgeS004G027082P01LogArgument.den = (9251781967919117485016582017626382506250000 : Nat) := N3.canonical hInt2 (-3412896845295324398239216937991973858742671) (11097725030579499469348184225500632040412532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 30084042084183033151357602301495253923666769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30084042084183033151357602301495253923666769 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30084042084183033151357602301495253923666769 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9251781967919117485016582017626382506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9251781967919117485016582017626382506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9251781967919117485016582017626382506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30084042084183033151357602301495253923666769 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (30084042084183033151357602301495253923666769 : Int) * 9251781967919117485016582017626382506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P01LogArgument / pow2z (2 : Int)) = N3.frac (30084042084183033151357602301495253923666769) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (30084042084183033151357602301495253923666769 : Int) * 3 ≤ (4 : Int) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57776385234156780306192505377536358328999693 rfl
  have hBridge42 : (q11EdgeS004G027082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt45 : (2 : Int) * 37007127871676469940066328070505530025000000 ≤ (30084042084183033151357602301495253923666769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16237870509196159573940150763474701721000307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30084042084183033151357602301495253923666769 : Int) - (Nat.log2 9251781967919117485016582017626382506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G027082P01LogDown_exact : rdn (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK) = q11EdgeS004G027082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogArgument = N3.frac (30084042084183033151357602301495253923666769) (9251781967919117485016582017626382506250000) := rfl
  have hInt10 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30084042084183033151357602301495253923666769 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (30084042084183033151357602301495253923666769 : Int) * 9251781967919117485016582017626382506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK) = N3.frac (30084042084183033151357602301495253923666769) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37007127871676469940066328070505530025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (893821163229 : Int) * 37007127871676469940066328070505530025000000 ≤ (30084042084183033151357602301495253923666769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35564999191631021395502587326614583063575744 rfl
  have hInt18 : (30084042084183033151357602301495253923666769 : Int) * 1099511627776 < ((893821163229 : Int)+1) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1442128680045448544563740743890946961424255 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK)) = N3.frac (893821163229) 1099511627776 := root129_rdn_cert (893821163229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P01LogDown = N3.frac (893821163229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (893821163229 : Int) * 1099511627776 = (893821163229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK)) = q11EdgeS004G027082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P01LogUp_exact : rup (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK) = q11EdgeS004G027082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogArgument = N3.frac (30084042084183033151357602301495253923666769) (9251781967919117485016582017626382506250000) := rfl
  have hInt10 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30084042084183033151357602301495253923666769 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (30084042084183033151357602301495253923666769 : Int) * 9251781967919117485016582017626382506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK) = N3.frac (30084042084183033151357602301495253923666769) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37007127871676469940066328070505530025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((893821163230 : Int)-1) * 37007127871676469940066328070505530025000000 < (30084042084183033151357602301495253923666769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35564999191631021395502587326614583063575743 rfl
  have hInt18 : (30084042084183033151357602301495253923666769 : Int) * 1099511627776 ≤ (893821163230 : Int) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442128680045448544563740743890946961424256 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK)) = N3.frac (893821163230) 1099511627776 := root129_rup_cert (893821163230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P01LogUp = N3.frac (446910581615) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (893821163230 : Int) * 549755813888 = (446910581615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P01LogArgument / pow2z q11EdgeS004G027082P01LogK)) = q11EdgeS004G027082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P01LogY_exact : logCoordinate q11EdgeS004G027082P01LogDown = q11EdgeS004G027082P01LogY := by
  have hBridge1 : q11EdgeS004G027082P01LogDown = N3.frac (893821163229) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((893821163229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-205690464547 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P01LogDown - (1 : Rat)) = N3.frac (-205690464547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((893821163229 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1993332791005 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P01LogDown + (1 : Rat)) = N3.frac (1993332791005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-205690464547 : Int) * 1099511627776 * (1993332791005 : Int) = (-205690464547 : Int) * 1099511627776 * (1993332791005 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P01LogDown - (1 : Rat)) / (q11EdgeS004G027082P01LogDown + (1 : Rat))) = N3.frac (-205690464547) (1993332791005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P01LogDown = ((q11EdgeS004G027082P01LogDown - (1 : Rat)) / (q11EdgeS004G027082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P01LogDown = N3.frac (-205690464547) (1993332791005) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt23 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-205690464547 : Int) * 1993332791005 = (-205690464547 : Int) * 1993332791005 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P01LogDown = q11EdgeS004G027082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P01LogH0 : Rat := ((688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012 : Rat) / 686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125)
def q11EdgeS004G027082P01LogH1 : Rat := ((57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143 : Rat) / 172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125)
def q11EdgeS004G027082P01LogH2 : Rat := ((8761129678172319802943579556764880686190040934147965445693707530441060861152 : Rat) / 43472248263376310112931494850162397276346768289558947844305471646699942078125)
def q11EdgeS004G027082P01LogH3 : Rat := ((1576040738347053915232912325262850599794259195331103 : Rat) / 10940885651900248996195598593633066084477212031933125)
def q11EdgeS004G027082P01LogH4 : Rat := ((44087908877503659073247156 : Rat) / 393364185953882517882092475)
def q11EdgeS004G027082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P01LogP1 : Rat := ((42308567205560663915209 : Rat) / 3973375615695783008910025)
def q11EdgeS004G027082P01LogP2 : Rat := ((1790014858987443285897391140267507484741513681 : Rat) / 15787713783405842707352956123568637928538545500625)
def q11EdgeS004G027082P01LogP3 : Rat := ((75732963960422439251637987786219493347768093268018320492726497474329 : Rat) / 62730516974568990061950209018993358263126649768483330222663018249206265625)
def q11EdgeS004G027082P01LogP4 : Rat := ((3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761 : Rat) / 249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625)
def q11EdgeS004G027082P01LogP5 : Rat := ((135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049 : Rat) / 990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625)
def q11EdgeS004G027082P01LogP6 : Rat := ((5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241 : Rat) / 3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625)
theorem q11EdgeS004G027082P01LogH6_exact : hsum (q11EdgeS004G027082P01LogY ^ 2) 6 0 = q11EdgeS004G027082P01LogH6 := by
  have hBridge1 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt2 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge6 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge8 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P01LogH5_exact : hsum (q11EdgeS004G027082P01LogY ^ 2) 5 1 = q11EdgeS004G027082P01LogH5 := by
  have hBridge1 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt2 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge6 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge8 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42308567205560663915209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3973375615695783008910025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH6)) = q11EdgeS004G027082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 5 0 q11EdgeS004G027082P01LogH6 q11EdgeS004G027082P01LogH5 q11EdgeS004G027082P01LogH6_exact hBridge32
theorem q11EdgeS004G027082P01LogH4_exact : hsum (q11EdgeS004G027082P01LogY ^ 2) 4 2 = q11EdgeS004G027082P01LogH4 := by
  have hBridge1 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt2 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge6 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge8 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogH4 = N3.frac (44087908877503659073247156) (393364185953882517882092475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43707131772653613098010275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42308567205560663915209 : Int) * (1 : Int) * (43707131772653613098010275 : Int) = (42308567205560663915209 : Int) * 3973375615695783008910025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH5) = N3.frac (42308567205560663915209) (43707131772653613098010275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43707131772653613098010275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (393364185953882517882092475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43707131772653613098010275 + (42308567205560663915209 : Int) * 9) * (393364185953882517882092475 : Int) = (44087908877503659073247156 : Int) * 9 * 43707131772653613098010275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH5)) = N3.frac (44087908877503659073247156) (393364185953882517882092475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393364185953882517882092475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393364185953882517882092475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44087908877503659073247156 : Int) * 393364185953882517882092475 = (44087908877503659073247156 : Int) * 393364185953882517882092475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH5)) = q11EdgeS004G027082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 4 1 q11EdgeS004G027082P01LogH5 q11EdgeS004G027082P01LogH4 q11EdgeS004G027082P01LogH5_exact hBridge32
theorem q11EdgeS004G027082P01LogH3_exact : hsum (q11EdgeS004G027082P01LogY ^ 2) 3 3 = q11EdgeS004G027082P01LogH3 := by
  have hBridge1 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt2 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge6 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge8 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogH3 = N3.frac (1576040738347053915232912325262850599794259195331103) (10940885651900248996195598593633066084477212031933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P01LogH4 = N3.frac (44087908877503659073247156) (393364185953882517882092475) := rfl
  have hInt19 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (393364185953882517882092475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1562983664557178428027942656233295154925316004561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42308567205560663915209 : Int) * (44087908877503659073247156 : Int) * (1562983664557178428027942656233295154925316004561875 : Int) = (1865296255696498172138524147079349266991884395604 : Int) * 3973375615695783008910025 * 393364185953882517882092475 := rfl
  have hBridge23 : ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH4) = N3.frac (1865296255696498172138524147079349266991884395604) (1562983664557178428027942656233295154925316004561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1562983664557178428027942656233295154925316004561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10940885651900248996195598593633066084477212031933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1562983664557178428027942656233295154925316004561875 + (1865296255696498172138524147079349266991884395604 : Int) * 7) * (10940885651900248996195598593633066084477212031933125 : Int) = (1576040738347053915232912325262850599794259195331103 : Int) * 7 * 1562983664557178428027942656233295154925316004561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH4)) = N3.frac (1576040738347053915232912325262850599794259195331103) (10940885651900248996195598593633066084477212031933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10940885651900248996195598593633066084477212031933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10940885651900248996195598593633066084477212031933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1576040738347053915232912325262850599794259195331103 : Int) * 10940885651900248996195598593633066084477212031933125 = (1576040738347053915232912325262850599794259195331103 : Int) * 10940885651900248996195598593633066084477212031933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH4)) = q11EdgeS004G027082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 3 2 q11EdgeS004G027082P01LogH4 q11EdgeS004G027082P01LogH3 q11EdgeS004G027082P01LogH4_exact hBridge32
theorem q11EdgeS004G027082P01LogH2_exact : hsum (q11EdgeS004G027082P01LogY ^ 2) 2 4 = q11EdgeS004G027082P01LogH2 := by
  have hBridge1 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt2 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge6 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge8 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogH2 = N3.frac (8761129678172319802943579556764880686190040934147965445693707530441060861152) (43472248263376310112931494850162397276346768289558947844305471646699942078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P01LogH3 = N3.frac (1576040738347053915232912325262850599794259195331103) (10940885651900248996195598593633066084477212031933125) := rfl
  have hInt19 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10940885651900248996195598593633066084477212031933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42308567205560663915209 : Int) * (1576040738347053915232912325262850599794259195331103 : Int) * (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) = (66680025497057780357280586732401230920687276236175876832613201101072445527 : Int) * 3973375615695783008910025 * 10940885651900248996195598593633066084477212031933125 := rfl
  have hBridge23 : ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH3) = N3.frac (66680025497057780357280586732401230920687276236175876832613201101072445527) (43472248263376310112931494850162397276346768289558947844305471646699942078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43472248263376310112931494850162397276346768289558947844305471646699942078125 + (66680025497057780357280586732401230920687276236175876832613201101072445527 : Int) * 5) * (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) = (8761129678172319802943579556764880686190040934147965445693707530441060861152 : Int) * 5 * 43472248263376310112931494850162397276346768289558947844305471646699942078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH3)) = N3.frac (8761129678172319802943579556764880686190040934147965445693707530441060861152) (43472248263376310112931494850162397276346768289558947844305471646699942078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8761129678172319802943579556764880686190040934147965445693707530441060861152 : Int) * 43472248263376310112931494850162397276346768289558947844305471646699942078125 = (8761129678172319802943579556764880686190040934147965445693707530441060861152 : Int) * 43472248263376310112931494850162397276346768289558947844305471646699942078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH3)) = q11EdgeS004G027082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 2 3 q11EdgeS004G027082P01LogH3 q11EdgeS004G027082P01LogH2 q11EdgeS004G027082P01LogH3_exact hBridge32
theorem q11EdgeS004G027082P01LogH1_exact : hsum (q11EdgeS004G027082P01LogY ^ 2) 1 5 = q11EdgeS004G027082P01LogH1 := by
  have hBridge1 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt2 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge6 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge8 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogH1 = N3.frac (57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143) (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P01LogH2 = N3.frac (8761129678172319802943579556764880686190040934147965445693707530441060861152) (43472248263376310112931494850162397276346768289558947844305471646699942078125) := rfl
  have hInt19 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43472248263376310112931494850162397276346768289558947844305471646699942078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42308567205560663915209 : Int) * (8761129678172319802943579556764880686190040934147965445693707530441060861152 : Int) * (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) = (370670843785585663220608651468739457572702833131491230320713376948584485468576617453188933450060768 : Int) * 3973375615695783008910025 * 43472248263376310112931494850162397276346768289558947844305471646699942078125 := rfl
  have hBridge23 : ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH2) = N3.frac (370670843785585663220608651468739457572702833131491230320713376948584485468576617453188933450060768) (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 + (370670843785585663220608651468739457572702833131491230320713376948584485468576617453188933450060768 : Int) * 3) * (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) = (57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143 : Int) * 3 * 172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH2)) = N3.frac (57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143) (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143 : Int) * 172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 = (57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143 : Int) * 172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH2)) = q11EdgeS004G027082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 1 4 q11EdgeS004G027082P01LogH2 q11EdgeS004G027082P01LogH1 q11EdgeS004G027082P01LogH2_exact hBridge32
theorem q11EdgeS004G027082P01LogH0_exact : hsum (q11EdgeS004G027082P01LogY ^ 2) 0 6 = q11EdgeS004G027082P01LogH0 := by
  have hBridge1 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt2 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge6 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge8 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P01LogH0 = N3.frac (688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012) (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P01LogH1 = N3.frac (57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143) (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125) := rfl
  have hInt19 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42308567205560663915209 : Int) * (57947861246843178953945767256578296098599919857209951144526041773349685592251238527355421696665295143 : Int) * (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) = (2451690981980569005633499075004186381801130678037676342763383661676208132034687472597902847119605198125921175269107911529887 : Int) * 3973375615695783008910025 * 172731571209172779872175475815328669923081651072235379742615985189203303320347985729706698289645703125 := rfl
  have hBridge23 : ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH1) = N3.frac (2451690981980569005633499075004186381801130678037676342763383661676208132034687472597902847119605198125921175269107911529887) (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 + (2451690981980569005633499075004186381801130678037676342763383661676208132034687472597902847119605198125921175269107911529887 : Int) * 1) * (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) = (688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012 : Int) * 1 * 686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH1)) = N3.frac (688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012) (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012 : Int) * 686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 = (688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012 : Int) * 686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P01LogY ^ 2) * q11EdgeS004G027082P01LogH1)) = q11EdgeS004G027082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 0 5 q11EdgeS004G027082P01LogH1 q11EdgeS004G027082P01LogH0 q11EdgeS004G027082P01LogH1_exact hBridge32
theorem q11EdgeS004G027082P01LogP0_exact : (q11EdgeS004G027082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P01LogP0 := by
  have hBridge1 : q11EdgeS004G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P01LogP1_exact : (q11EdgeS004G027082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P01LogP1 := by
  have hBridge1 : q11EdgeS004G027082P01LogP1 = N3.frac (42308567205560663915209) (3973375615695783008910025) := rfl
  have hBridge2 : q11EdgeS004G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt4 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge8 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge10 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42308567205560663915209 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1 * 3973375615695783008910025 := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogP0 * (q11EdgeS004G027082P01LogY ^ 2)) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42308567205560663915209 : Int) * 3973375615695783008910025 = (42308567205560663915209 : Int) * 3973375615695783008910025 := rfl
  have hBridge19 : (q11EdgeS004G027082P01LogP0 * (q11EdgeS004G027082P01LogY ^ 2)) = q11EdgeS004G027082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 0 q11EdgeS004G027082P01LogP0 q11EdgeS004G027082P01LogP1 q11EdgeS004G027082P01LogP0_exact hBridge19
theorem q11EdgeS004G027082P01LogP2_exact : (q11EdgeS004G027082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P01LogP2 := by
  have hBridge1 : q11EdgeS004G027082P01LogP2 = N3.frac (1790014858987443285897391140267507484741513681) (15787713783405842707352956123568637928538545500625) := rfl
  have hBridge2 : q11EdgeS004G027082P01LogP1 = N3.frac (42308567205560663915209) (3973375615695783008910025) := rfl
  have hBridge3 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt4 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge8 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge10 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge9.trans hBridge8
  have hInt11 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15787713783405842707352956123568637928538545500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42308567205560663915209 : Int) * (42308567205560663915209 : Int) * (15787713783405842707352956123568637928538545500625 : Int) = (1790014858987443285897391140267507484741513681 : Int) * 3973375615695783008910025 * 3973375615695783008910025 := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogP1 * (q11EdgeS004G027082P01LogY ^ 2)) = N3.frac (1790014858987443285897391140267507484741513681) (15787713783405842707352956123568637928538545500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15787713783405842707352956123568637928538545500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15787713783405842707352956123568637928538545500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1790014858987443285897391140267507484741513681 : Int) * 15787713783405842707352956123568637928538545500625 = (1790014858987443285897391140267507484741513681 : Int) * 15787713783405842707352956123568637928538545500625 := rfl
  have hBridge19 : (q11EdgeS004G027082P01LogP1 * (q11EdgeS004G027082P01LogY ^ 2)) = q11EdgeS004G027082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 1 q11EdgeS004G027082P01LogP1 q11EdgeS004G027082P01LogP2 q11EdgeS004G027082P01LogP1_exact hBridge19
theorem q11EdgeS004G027082P01LogP3_exact : (q11EdgeS004G027082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P01LogP3 := by
  have hBridge1 : q11EdgeS004G027082P01LogP3 = N3.frac (75732963960422439251637987786219493347768093268018320492726497474329) (62730516974568990061950209018993358263126649768483330222663018249206265625) := rfl
  have hBridge2 : q11EdgeS004G027082P01LogP2 = N3.frac (1790014858987443285897391140267507484741513681) (15787713783405842707352956123568637928538545500625) := rfl
  have hBridge3 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt4 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge8 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge10 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge9.trans hBridge8
  have hInt11 : (15787713783405842707352956123568637928538545500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62730516974568990061950209018993358263126649768483330222663018249206265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1790014858987443285897391140267507484741513681 : Int) * (42308567205560663915209 : Int) * (62730516974568990061950209018993358263126649768483330222663018249206265625 : Int) = (75732963960422439251637987786219493347768093268018320492726497474329 : Int) * 15787713783405842707352956123568637928538545500625 * 3973375615695783008910025 := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogP2 * (q11EdgeS004G027082P01LogY ^ 2)) = N3.frac (75732963960422439251637987786219493347768093268018320492726497474329) (62730516974568990061950209018993358263126649768483330222663018249206265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62730516974568990061950209018993358263126649768483330222663018249206265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62730516974568990061950209018993358263126649768483330222663018249206265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75732963960422439251637987786219493347768093268018320492726497474329 : Int) * 62730516974568990061950209018993358263126649768483330222663018249206265625 = (75732963960422439251637987786219493347768093268018320492726497474329 : Int) * 62730516974568990061950209018993358263126649768483330222663018249206265625 := rfl
  have hBridge19 : (q11EdgeS004G027082P01LogP2 * (q11EdgeS004G027082P01LogY ^ 2)) = q11EdgeS004G027082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 2 q11EdgeS004G027082P01LogP2 q11EdgeS004G027082P01LogP3 q11EdgeS004G027082P01LogP2_exact hBridge19
theorem q11EdgeS004G027082P01LogP4_exact : (q11EdgeS004G027082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P01LogP4 := by
  have hBridge1 : q11EdgeS004G027082P01LogP4 = N3.frac (3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761) (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625) := rfl
  have hBridge2 : q11EdgeS004G027082P01LogP3 = N3.frac (75732963960422439251637987786219493347768093268018320492726497474329) (62730516974568990061950209018993358263126649768483330222663018249206265625) := rfl
  have hBridge3 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt4 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge8 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge10 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge9.trans hBridge8
  have hInt11 : (62730516974568990061950209018993358263126649768483330222663018249206265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75732963960422439251637987786219493347768093268018320492726497474329 : Int) * (42308567205560663915209 : Int) * (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 : Int) = (3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761 : Int) * 62730516974568990061950209018993358263126649768483330222663018249206265625 * 3973375615695783008910025 := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogP3 * (q11EdgeS004G027082P01LogY ^ 2)) = N3.frac (3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761) (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761 : Int) * 249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 = (3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761 : Int) * 249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 := rfl
  have hBridge19 : (q11EdgeS004G027082P01LogP3 * (q11EdgeS004G027082P01LogY ^ 2)) = q11EdgeS004G027082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 3 q11EdgeS004G027082P01LogP3 q11EdgeS004G027082P01LogP4 q11EdgeS004G027082P01LogP3_exact hBridge19
theorem q11EdgeS004G027082P01LogP5_exact : (q11EdgeS004G027082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P01LogP5 := by
  have hBridge1 : q11EdgeS004G027082P01LogP5 = N3.frac (135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049) (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625) := rfl
  have hBridge2 : q11EdgeS004G027082P01LogP4 = N3.frac (3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761) (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625) := rfl
  have hBridge3 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt4 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge8 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge10 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge9.trans hBridge8
  have hInt11 : (249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3204153195395836471352388251896637921383633154421657179531163559429103854861619747110169761 : Int) * (42308567205560663915209 : Int) * (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 : Int) = (135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049 : Int) * 249251906506742828098377309978829249528256350753586406555001421629441996133258276666243431875390625 * 3973375615695783008910025 := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogP4 * (q11EdgeS004G027082P01LogY ^ 2)) = N3.frac (135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049) (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049 : Int) * 990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 = (135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049 : Int) * 990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 := rfl
  have hBridge19 : (q11EdgeS004G027082P01LogP4 * (q11EdgeS004G027082P01LogY ^ 2)) = q11EdgeS004G027082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 4 q11EdgeS004G027082P01LogP4 q11EdgeS004G027082P01LogP5 q11EdgeS004G027082P01LogP4_exact hBridge19
theorem q11EdgeS004G027082P01LogP6_exact : (q11EdgeS004G027082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P01LogP6 := by
  have hBridge1 : q11EdgeS004G027082P01LogP6 = N3.frac (5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241) (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625) := rfl
  have hBridge2 : q11EdgeS004G027082P01LogP5 = N3.frac (135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049) (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625) := rfl
  have hBridge3 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hInt4 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge8 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge10 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge9.trans hBridge8
  have hInt11 : (990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135563130804316697000862633261187319374831974237901632994516009050291178252594274761894712088549464246662899795049 : Int) * (42308567205560663915209 : Int) * (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 : Int) = (5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241 : Int) * 990371447479577027728050987974690833120568080621823974125503707328040669703637309152030910978494258288309924329902353515625 * 3973375615695783008910025 := rfl
  have hBridge15 : (q11EdgeS004G027082P01LogP5 * (q11EdgeS004G027082P01LogY ^ 2)) = N3.frac (5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241) (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241 : Int) * 3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 = (5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241 : Int) * 3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 := rfl
  have hBridge19 : (q11EdgeS004G027082P01LogP5 * (q11EdgeS004G027082P01LogY ^ 2)) = q11EdgeS004G027082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01LogY ^ 2) 5 q11EdgeS004G027082P01LogP5 q11EdgeS004G027082P01LogP6 q11EdgeS004G027082P01LogP5_exact hBridge19
def q11EdgeS004G027082P01LogPositive : QI := ⟨((648260340275 : Rat) / 549755813888), ((1296520680553 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P01LogPositive_exact : logPos q11EdgeS004G027082P01LogArgument q11EdgeS004G027082P01LogK = q11EdgeS004G027082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P01LogArgument q11EdgeS004G027082P01LogK q11EdgeS004G027082P01LogDown q11EdgeS004G027082P01LogUp q11EdgeS004G027082P01LogY q11EdgeS004G027082P01LogH0 q11EdgeS004G027082P01LogP6 q11EdgeS004G027082P01LogPositive
    q11EdgeS004G027082P01LogDown_exact q11EdgeS004G027082P01LogUp_exact q11EdgeS004G027082P01LogY_exact q11EdgeS004G027082P01LogH0_exact q11EdgeS004G027082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P01LogDown = N3.frac (893821163229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P01LogUp = N3.frac (446910581615) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G027082P01LogY = N3.frac (-205690464547) (1993332791005) := rfl
  have hBridge7 : q11EdgeS004G027082P01LogH0 = N3.frac (688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012) (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125) := rfl
  have hBridge8 : q11EdgeS004G027082P01LogP6 = N3.frac (5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241) (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (893821163229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893821163228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1993332791005 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1993332791004 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-205690464547 : Int) * 1 < (0 : Int) * 1993332791005 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205690464546 rfl
  have hBridge16 : q11EdgeS004G027082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082P01LogY) = N3.frac (205690464547) (1993332791005) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-205690464547) (1993332791005))
  have hInt18 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-205690464547 : Int) * (688779104085327449221172833741464933734354810548961690411737452840008392236655342714955324155216126191924698735891438897858012 : Int) * (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 : Int) = (-141675293889577468556913593520458318316130012475140106189296672376059830666536225804568652829837375329602765363028533729060680171525900564 : Int) * 1993332791005 * 686327413103346880215539334666460747352553679870924014068974069178332184104620655242357421308096520993798777560622330986328125 := rfl
  have hBridge22 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0) = N3.frac (-141675293889577468556913593520458318316130012475140106189296672376059830666536225804568652829837375329602765363028533729060680171525900564) (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-141675293889577468556913593520458318316130012475140106189296672376059830666536225804568652829837375329602765363028533729060680171525900564 : Int) * (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 : Int) = (-283350587779154937113827187040916636632260024950280212378593344752119661333072451609137305659674750659205530726057067458121360343051801128 : Int) * 1 * 1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) = N3.frac (-283350587779154937113827187040916636632260024950280212378593344752119661333072451609137305659674750659205530726057067458121360343051801128) (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7843999267268208946484019511113331348505727697676434903113592988184575526325310856660913913701163126581571385023386616177600127268560197361114401826905517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205690464547 : Int) * (5735481830230644034839356654882686611878483958007726694620466918907952500378684869142431020781902704569281957081204727879942416014000241 : Int) * (7843999267268208946484019511113331348505727697676434903113592988184575526325310856660913913701163126581571385023386616177600127268560197361114401826905517578125 : Int) = (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827 : Int) * 1993332791005 * 3935117759896688198154733546508219600533921382560432326827051543020766103782119052162827395358063414110956181000702674575424979248075326758056640625 := rfl
  have hBridge32 : ((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) = N3.frac (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827) (7843999267268208946484019511113331348505727697676434903113592988184575526325310856660913913701163126581571385023386616177600127268560197361114401826905517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1993332791005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-205690464547 : Int) * (-205690464547 : Int) * (3973375615695783008910025 : Int) = (42308567205560663915209 : Int) * 1993332791005 * 1993332791005 := rfl
  have hBridge37 : (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) = N3.frac (42308567205560663915209) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082P01LogY ^ 2) = (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogY) := pow_two q11EdgeS004G027082P01LogY
  have hBridge39 : (q11EdgeS004G027082P01LogY ^ 2) = N3.frac (42308567205560663915209) (3973375615695783008910025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3973375615695783008910025 - (42308567205560663915209 : Int) * 1) * (3973375615695783008910025 : Int) = (3931067048490222344994816 : Int) * 1 * 3973375615695783008910025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2)) = N3.frac (3931067048490222344994816) (3973375615695783008910025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7843999267268208946484019511113331348505727697676434903113592988184575526325310856660913913701163126581571385023386616177600127268560197361114401826905517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3973375615695783008910025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7760476237417060147583145811464582245037422091765676401778617870928991935000896860171525437691616082752616415869047776725824705790631164580608553779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3931067048490222344994816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827 : Int) * 3973375615695783008910025 * (7760476237417060147583145811464582245037422091765676401778617870928991935000896860171525437691616082752616415869047776725824705790631164580608553779200000000000 : Int) = (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827 : Int) * 7843999267268208946484019511113331348505727697676434903113592988184575526325310856660913913701163126581571385023386616177600127268560197361114401826905517578125 * (3931067048490222344994816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))) = N3.frac (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827) (7760476237417060147583145811464582245037422091765676401778617870928991935000896860171525437691616082752616415869047776725824705790631164580608553779200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7760476237417060147583145811464582245037422091765676401778617870928991935000896860171525437691616082752616415869047776725824705790631164580608553779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827 : Int) * (3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 : Int) = (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827 : Int) * 1 * 7760476237417060147583145811464582245037422091765676401778617870928991935000896860171525437691616082752616415869047776725824705790631164580608553779200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2)))) = N3.frac (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827) (3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G027082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G027082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((446910581615 : Int) * 1099511627776 - (893821163229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G027082P01LogUp - q11EdgeS004G027082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (893821163229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (893821163229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (893821163229 : Int) = (1 : Int) * 1099511627776 * (893821163229 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082P01LogUp - q11EdgeS004G027082P01LogDown) / q11EdgeS004G027082P01LogDown) = N3.frac (1) (893821163229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59755667028111363136390222748277283286788150106595708293695357606153237899506905823320745870225443837195146402191667880788850234587859967270685864099840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-283350587779154937113827187040916636632260024950280212378593344752119661333072451609137305659674750659205530726057067458121360343051801128 : Int) * 3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 - (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827 : Int) * 1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625) * (59755667028111363136390222748277283286788150106595708293695357606153237899506905823320745870225443837195146402191667880788850234587859967270685864099840000000000 : Int) = (-12376335097673415282082351537382430903665630136019249773773929974530374913512044841564502872845155845775526853529165312481747915536477851907633543847983663574763 : Int) * 1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 * 3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) = N3.frac (-12376335097673415282082351537382430903665630136019249773773929974530374913512044841564502872845155845775526853529165312481747915536477851907633543847983663574763) (59755667028111363136390222748277283286788150106595708293695357606153237899506905823320745870225443837195146402191667880788850234587859967270685864099840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59755667028111363136390222748277283286788150106595708293695357606153237899506905823320745870225443837195146402191667880788850234587859967270685864099840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2917757179107000153144053845130726722987702641923618569028093633112951069311860635904333294444601749863044257919515033241643077860735349964388958208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12376335097673415282082351537382430903665630136019249773773929974530374913512044841564502872845155845775526853529165312481747915536477851907633543847983663574763 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 59755667028111363136390222748277283286788150106595708293695357606153237899506905823320745870225443837195146402191667880788850234587859967270685864099840000000000) * (2917757179107000153144053845130726722987702641923618569028093633112951069311860635904333294444601749863044257919515033241643077860735349964388958208000000000000000000000 : Int) = (3440557087322028311169795368885615641181952922805336247710679622028222672487329292962295637889496935337015868024034158243195464475223446019992550418742889827247209080097 : Int) * 59755667028111363136390222748277283286788150106595708293695357606153237899506905823320745870225443837195146402191667880788850234587859967270685864099840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) + ((q11EdgeS004G027082P01LogK : Rat) * L2.lo)) = N3.frac (3440557087322028311169795368885615641181952922805336247710679622028222672487329292962295637889496935337015868024034158243195464475223446019992550418742889827247209080097) (2917757179107000153144053845130726722987702641923618569028093633112951069311860635904333294444601749863044257919515033241643077860735349964388958208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (298778335140556815681951113741386416433940750532978541468476788030766189497534529116603729351127219185975732010958339403944251172939299836353429320499200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-283350587779154937113827187040916636632260024950280212378593344752119661333072451609137305659674750659205530726057067458121360343051801128 : Int) * 3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 + (1179733922061018959681101722861435764984702853636696544431896646404222527735501884150826542173532978473411305298258316680038077993529241627059955827 : Int) * 1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625) * (298778335140556815681951113741386416433940750532978541468476788030766189497534529116603729351127219185975732010958339403944251172939299836353429320499200000000000 : Int) = (-61881675488185397386414360767121264853007489572288604629409598604809362484013973938551247074066551941382910188960921221392807796913663395527164216029351084676457 : Int) * 1368078937904536045246700437942056952285543991411192253112385967892216839612280987631020203311842696196499493572272476609706335902978515625 * 3880238118708530073791572905732291122518711045882838200889308935464495967500448430085762718845808041376308207934523888362912352895315582290304276889600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) = N3.frac (-61881675488185397386414360767121264853007489572288604629409598604809362484013973938551247074066551941382910188960921221392807796913663395527164216029351084676457) (298778335140556815681951113741386416433940750532978541468476788030766189497534529116603729351127219185975732010958339403944251172939299836353429320499200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (298778335140556815681951113741386416433940750532978541468476788030766189497534529116603729351127219185975732010958339403944251172939299836353429320499200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (893821163229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (99592778380185605227317037913795472144646916844326180489492262676922063165844843038867909783709073061991910670319446467981417057646433278784476440166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-61881675488185397386414360767121264853007489572288604629409598604809362484013973938551247074066551941382910188960921221392807796913663395527164216029351084676457 : Int) * 893821163229 + (1 : Int) * 298778335140556815681951113741386416433940750532978541468476788030766189497534529116603729351127219185975732010958339403944251172939299836353429320499200000000000) * (99592778380185605227317037913795472144646916844326180489492262676922063165844843038867909783709073061991910670319446467981417057646433278784476440166400000000000 : Int) = (-20627225162617042188068381170254994566853257775120114429243927226968714865202854082550915144286592873363566608984524125491616750092958828195719587674850361558819 : Int) * 298778335140556815681951113741386416433940750532978541468476788030766189497534529116603729351127219185975732010958339403944251172939299836353429320499200000000000 * 893821163229 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) + ((q11EdgeS004G027082P01LogUp - q11EdgeS004G027082P01LogDown) / q11EdgeS004G027082P01LogDown)) = N3.frac (-20627225162617042188068381170254994566853257775120114429243927226968714865202854082550915144286592873363566608984524125491616750092958828195719587674850361558819) (99592778380185605227317037913795472144646916844326180489492262676922063165844843038867909783709073061991910670319446467981417057646433278784476440166400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (99592778380185605227317037913795472144646916844326180489492262676922063165844843038867909783709073061991910670319446467981417057646433278784476440166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (972585726369000051048017948376908907662567547307872856342697877704317023103953545301444431481533916621014752639838344413881025953578449988129652736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20627225162617042188068381170254994566853257775120114429243927226968714865202854082550915144286592873363566608984524125491616750092958828195719587674850361558819 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 99592778380185605227317037913795472144646916844326180489492262676922063165844843038867909783709073061991910670319446467981417057646433278784476440166400000000000) * (972585726369000051048017948376908907662567547307872856342697877704317023103953545301444431481533916621014752639838344413881025953578449988129652736000000000000000000000 : Int) = (1146852362442355627964164116602588952168503446866813509699151507124028934627575309686101479916163918768003147086769552175810730317995801843118927804168352054622978738421 : Int) * 99592778380185605227317037913795472144646916844326180489492262676922063165844843038867909783709073061991910670319446467981417057646433278784476440166400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) + ((q11EdgeS004G027082P01LogUp - q11EdgeS004G027082P01LogDown) / q11EdgeS004G027082P01LogDown)) + ((q11EdgeS004G027082P01LogK : Rat) * L2.hi)) = N3.frac (1146852362442355627964164116602588952168503446866813509699151507124028934627575309686101479916163918768003147086769552175810730317995801843118927804168352054622978738421) (972585726369000051048017948376908907662567547307872856342697877704317023103953545301444431481533916621014752639838344413881025953578449988129652736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2917757179107000153144053845130726722987702641923618569028093633112951069311860635904333294444601749863044257919515033241643077860735349964388958208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1296520680550 : Int) * 2917757179107000153144053845130726722987702641923618569028093633112951069311860635904333294444601749863044257919515033241643077860735349964388958208000000000000000000000 ≤ (3440557087322028311169795368885615641181952922805336247710679622028222672487329292962295637889496935337015868024034158243195464475223446019992550418742889827247209080097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2240641292975035293515522183767440160453221864464195442758201835668589790458890202286441580010721624868027995790857712696078695490087389564076759182810292810460033974272 rfl
  have hInt115 : (3440557087322028311169795368885615641181952922805336247710679622028222672487329292962295637889496935337015868024034158243195464475223446019992550418742889827247209080097 : Int) * 1099511627776 < ((1296520680550 : Int)+1) * 2917757179107000153144053845130726722987702641923618569028093633112951069311860635904333294444601749863044257919515033241643077860735349964388958208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677115886131964859628531661363286562534480777459423126269891797444361278852970433617891714433880124995016262128657320545564382370647960400312199025189707189539966025727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) + ((q11EdgeS004G027082P01LogK : Rat) * L2.lo))) = N3.frac (1296520680550) 1099511627776 := root129_rdn_cert (1296520680550 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (972585726369000051048017948376908907662567547307872856342697877704317023103953545301444431481533916621014752639838344413881025953578449988129652736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1296520680553 : Int)-1) * 972585726369000051048017948376908907662567547307872856342697877704317023103953545301444431481533916621014752639838344413881025953578449988129652736000000000000000000000 < (1146852362442355627964164116602588952168503446866813509699151507124028934627575309686101479916163918768003147086769552175810730317995801843118927804168352054622978738421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648365410253781580580904929842425891124077950618855507057540012591863092970841493094875139898105401029593779470223299533411452130879607826821335249945418655112621981695 rfl
  have hInt119 : (1146852362442355627964164116602588952168503446866813509699151507124028934627575309686101479916163918768003147086769552175810730317995801843118927804168352054622978738421 : Int) * 1099511627776 ≤ (1296520680553 : Int) * 972585726369000051048017948376908907662567547307872856342697877704317023103953545301444431481533916621014752639838344413881025953578449988129652736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324220316115218470467113018534483016538489596689017349285157865112453930133112052206569291583428515591420973169615044880469573822698842161308317486054581344887378018304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) + ((q11EdgeS004G027082P01LogUp - q11EdgeS004G027082P01LogDown) / q11EdgeS004G027082P01LogDown)) + ((q11EdgeS004G027082P01LogK : Rat) * L2.hi))) = N3.frac (1296520680553) 1099511627776 := root129_rup_cert (1296520680553 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082P01LogPositive.lo = N3.frac (648260340275) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G027082P01LogPositive.hi = N3.frac (1296520680553) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1296520680550 : Int) * 549755813888 = (648260340275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) + ((q11EdgeS004G027082P01LogK : Rat) * L2.lo))) = q11EdgeS004G027082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1296520680553 : Int) * 1099511627776 = (1296520680553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082P01LogY * q11EdgeS004G027082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P01LogY) * q11EdgeS004G027082P01LogP6) / ((1 : Rat) - (q11EdgeS004G027082P01LogY ^ 2))))) + ((q11EdgeS004G027082P01LogUp - q11EdgeS004G027082P01LogDown) / q11EdgeS004G027082P01LogDown)) + ((q11EdgeS004G027082P01LogK : Rat) * L2.hi))) = q11EdgeS004G027082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082P01LogValue : QI := ⟨((648260340275 : Rat) / 549755813888), ((1296520680553 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P01LogValue_exact : logI q11EdgeS004G027082P01LogArgument = q11EdgeS004G027082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P01LogArgument q11EdgeS004G027082P01LogK q11EdgeS004G027082P01LogPositive q11EdgeS004G027082P01LogValue q11EdgeS004G027082P01LogK_exact q11EdgeS004G027082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P01LogArgument = N3.frac (30084042084183033151357602301495253923666769) (9251781967919117485016582017626382506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9251781967919117485016582017626382506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9251781967919117485016582017626382506249999 rfl
  have hInt7 : (0 : Int) * 9251781967919117485016582017626382506250000 < (30084042084183033151357602301495253923666769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30084042084183033151357602301495253923666768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P01LogPositive.lo = N3.frac (648260340275) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G027082P01LogPositive.hi = N3.frac (1296520680553) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082P01LogValue.lo = N3.frac (648260340275) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G027082P01LogValue.hi = N3.frac (1296520680553) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (648260340275 : Int) * 549755813888 = (648260340275 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G027082P01LogPositive.lo = q11EdgeS004G027082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1296520680553 : Int) * 1099511627776 = (1296520680553 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082P01LogPositive.hi = q11EdgeS004G027082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P01AtanMagnitude : Rat := ((4794012707658602847863 : Rat) / 2664861017575000000000)
def q11EdgeS004G027082P01AtanReduced : Rat := ((2664861017575000000000 : Rat) / 4794012707658602847863)
def q11EdgeS004G027082P01AtanRatio : Rat := ((535709327491397152137 : Rat) / 12252886432892205695726)
def q11EdgeS004G027082P01AtanDown : Rat := ((48071826823 : Rat) / 1099511627776)
def q11EdgeS004G027082P01AtanUp : Rat := ((6008978353 : Rat) / 137438953472)
def q11EdgeS004G027082P01AtanIndex : Nat := 2
theorem q11EdgeS004G027082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P01AtanArgument = q11EdgeS004G027082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P01AtanArgument = N3.frac (4794012707658602847863) (2664861017575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt5 : (0 : Int) * 2664861017575000000000 ≤ (4794012707658602847863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4794012707658602847863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P01AtanMagnitude = N3.frac (4794012707658602847863) (2664861017575000000000) := rfl
  have hInt8 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4794012707658602847863 : Int) * 2664861017575000000000 = (4794012707658602847863 : Int) * 2664861017575000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P01AtanArgument = q11EdgeS004G027082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P01AtanMagnitude = q11EdgeS004G027082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P01AtanMagnitude = N3.frac (4794012707658602847863) (2664861017575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt5 : (1 : Int) * 2664861017575000000000 < (4794012707658602847863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2129151690083602847862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2664861017575000000000 * (4794012707658602847863 : Int) = (2664861017575000000000 : Int) * 1 * (4794012707658602847863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082P01AtanMagnitude) = N3.frac (2664861017575000000000) (4794012707658602847863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082P01AtanReduced = N3.frac (2664861017575000000000) (4794012707658602847863) := rfl
  have hInt14 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2664861017575000000000 : Int) * 4794012707658602847863 = (2664861017575000000000 : Int) * 4794012707658602847863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082P01AtanMagnitude) = q11EdgeS004G027082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082P01AtanIndex_exact : atIdx q11EdgeS004G027082P01AtanReduced = q11EdgeS004G027082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P01AtanReduced = N3.frac (2664861017575000000000) (4794012707658602847863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4794012707658602847863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4794012707658602847862 rfl
  have hInt12 : (1 : Int) * 4794012707658602847863 ≤ (2664861017575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16524875432941397152137 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4794012707658602847863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4794012707658602847862 rfl
  have hInt24 : (3 : Int) * 4794012707658602847863 ≤ (2664861017575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6936850017624191456411 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4794012707658602847863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4794012707658602847862 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2664861017575000000000 : Int) * 8 < (5 : Int) * 4794012707658602847863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2651175397693014239314 rfl
  have hBridge37 : q11EdgeS004G027082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G027082P01AtanIndex]
theorem q11EdgeS004G027082P01AtanRatio_exact : (q11EdgeS004G027082P01AtanReduced - (q11EdgeS004G027082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P01AtanReduced * ((q11EdgeS004G027082P01AtanIndex : Rat) / 4)) = q11EdgeS004G027082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P01AtanReduced = N3.frac (2664861017575000000000) (4794012707658602847863) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G027082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G027082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9588025415317205695726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2664861017575000000000 : Int) * 2 - (1 : Int) * 4794012707658602847863) * (9588025415317205695726 : Int) = (535709327491397152137 : Int) * 4794012707658602847863 * 2 := rfl
  have hBridge16 : (q11EdgeS004G027082P01AtanReduced - ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (535709327491397152137) (9588025415317205695726) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2664861017575000000000 : Int) * (1 : Int) * (4794012707658602847863 : Int) = (1332430508787500000000 : Int) * 4794012707658602847863 * 2 := rfl
  have hBridge22 : (q11EdgeS004G027082P01AtanReduced * ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1332430508787500000000) (4794012707658602847863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4794012707658602847863 + (1332430508787500000000 : Int) * 1) * (4794012707658602847863 : Int) = (6126443216446102847863 : Int) * 1 * 4794012707658602847863 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P01AtanReduced * ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6126443216446102847863) (4794012707658602847863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9588025415317205695726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4794012707658602847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12252886432892205695726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6126443216446102847863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (535709327491397152137 : Int) * 4794012707658602847863 * (12252886432892205695726 : Int) = (535709327491397152137 : Int) * 9588025415317205695726 * (6126443216446102847863 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P01AtanReduced - ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P01AtanReduced * ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (535709327491397152137) (12252886432892205695726) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P01AtanRatio = N3.frac (535709327491397152137) (12252886432892205695726) := rfl
  have hInt35 : (12252886432892205695726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12252886432892205695726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (535709327491397152137 : Int) * 12252886432892205695726 = (535709327491397152137 : Int) * 12252886432892205695726 := rfl
  have hBridge38 : ((q11EdgeS004G027082P01AtanReduced - ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P01AtanReduced * ((q11EdgeS004G027082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P01AtanDown_exact : rdn q11EdgeS004G027082P01AtanRatio = q11EdgeS004G027082P01AtanDown := by
  have hBridge1 : q11EdgeS004G027082P01AtanRatio = N3.frac (535709327491397152137) (12252886432892205695726) := rfl
  have hInt2 : 0 < (12252886432892205695726 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48071826823 : Int) * 12252886432892205695726 ≤ (535709327491397152137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 972026151209083698814 rfl
  have hInt4 : (535709327491397152137 : Int) * 1099511627776 < ((48071826823 : Int)+1) * 12252886432892205695726 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11280860281683121996911 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P01AtanRatio) = N3.frac (48071826823) 1099511627776 := root129_rdn_cert (48071826823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48071826823 : Int) * 1099511627776 = (48071826823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P01AtanRatio) = q11EdgeS004G027082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P01AtanUp_exact : rup q11EdgeS004G027082P01AtanRatio = q11EdgeS004G027082P01AtanUp := by
  have hBridge1 : q11EdgeS004G027082P01AtanRatio = N3.frac (535709327491397152137) (12252886432892205695726) := rfl
  have hInt2 : 0 < (12252886432892205695726 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48071826824 : Int)-1) * 12252886432892205695726 < (535709327491397152137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972026151209083698813 rfl
  have hInt4 : (535709327491397152137 : Int) * 1099511627776 ≤ (48071826824 : Int) * 12252886432892205695726 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11280860281683121996912 rfl
  have hBridge5 : (rup q11EdgeS004G027082P01AtanRatio) = N3.frac (48071826824) 1099511627776 := root129_rup_cert (48071826824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P01AtanUp = N3.frac (6008978353) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48071826824 : Int) * 137438953472 = (6008978353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P01AtanRatio) = q11EdgeS004G027082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P01AtanH0 : Rat := ((8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G027082P01AtanH1 : Rat := ((2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G027082P01AtanH2 : Rat := ((1222755692023688554752603706826250134267951558467764947696531659437340907413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G027082P01AtanH3 : Rat := ((144473883068407814059230785735349706174541419263199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G027082P01AtanH4 : Rat := ((13277385910954016401307975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P01AtanP1 : Rat := ((2310900534100502273329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082P01AtanP2 : Rat := ((5340261278505986670218500822316297024742241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082P01AtanP3 : Rat := ((12340812640735715717065499112063300265176499685728488180753990289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082P01AtanP4 : Rat := ((28518390522710395328560053991692564446155107332401362267759651801104997815332489702081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082P01AtanP5 : Rat := ((65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082P01AtanP6 : Rat := ((152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082P01AtanH6_exact : hsum (-q11EdgeS004G027082P01AtanDown ^ 2) 6 0 = q11EdgeS004G027082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge8 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (-2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P01AtanH5_exact : hsum (-q11EdgeS004G027082P01AtanDown ^ 2) 5 1 = q11EdgeS004G027082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge8 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (-2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2310900534100502273329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH6)) = q11EdgeS004G027082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P01AtanDown ^ 2) 5 0 q11EdgeS004G027082P01AtanH6 q11EdgeS004G027082P01AtanH5 q11EdgeS004G027082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00aab0d1bad0f7fc : q11EdgeS004G027082P01AtanH4 = N3.frac (13277385910954016401307975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanH4_exact : hsum (-q11EdgeS004G027082P01AtanDown ^ 2) 4 2 = q11EdgeS004G027082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge8 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (-2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P01AtanH4 = N3.frac (13277385910954016401307975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_00aab0d1bad0f7fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2310900534100502273329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2310900534100502273329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH5) = N3.frac (-2310900534100502273329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2310900534100502273329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277385910954016401307975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH5)) = N3.frac (13277385910954016401307975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277385910954016401307975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277385910954016401307975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH5)) = q11EdgeS004G027082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P01AtanDown ^ 2) 4 1 q11EdgeS004G027082P01AtanH5 q11EdgeS004G027082P01AtanH4 q11EdgeS004G027082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_79c1584130f649d1 : q11EdgeS004G027082P01AtanH3 = N3.frac (144473883068407814059230785735349706174541419263199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanH3_exact : hsum (-q11EdgeS004G027082P01AtanDown ^ 2) 3 3 = q11EdgeS004G027082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge8 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (-2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P01AtanH3 = N3.frac (144473883068407814059230785735349706174541419263199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79c1584130f649d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P01AtanH4 = N3.frac (13277385910954016401307975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_00aab0d1bad0f7fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2310900534100502273329 : Int) * (13277385910954016401307975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-30682718193082120419144671937473253056557498775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH4) = N3.frac (-30682718193082120419144671937473253056557498775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-30682718193082120419144671937473253056557498775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144473883068407814059230785735349706174541419263199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH4)) = N3.frac (144473883068407814059230785735349706174541419263199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144473883068407814059230785735349706174541419263199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144473883068407814059230785735349706174541419263199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH4)) = q11EdgeS004G027082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P01AtanDown ^ 2) 3 2 q11EdgeS004G027082P01AtanH4 q11EdgeS004G027082P01AtanH3 q11EdgeS004G027082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c6ddac2e9ea82c1 : q11EdgeS004G027082P01AtanH2 = N3.frac (1222755692023688554752603706826250134267951558467764947696531659437340907413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanH2_exact : hsum (-q11EdgeS004G027082P01AtanDown ^ 2) 2 4 = q11EdgeS004G027082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge8 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (-2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P01AtanH2 = N3.frac (1222755692023688554752603706826250134267951558467764947696531659437340907413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c6ddac2e9ea82c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P01AtanH3 = N3.frac (144473883068407814059230785735349706174541419263199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79c1584130f649d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2310900534100502273329 : Int) * (144473883068407814059230785735349706174541419263199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-333864773546357129724292237718479440098956413407798056348287611688919471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH3) = N3.frac (-333864773546357129724292237718479440098956413407798056348287611688919471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-333864773546357129724292237718479440098956413407798056348287611688919471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222755692023688554752603706826250134267951558467764947696531659437340907413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH3)) = N3.frac (1222755692023688554752603706826250134267951558467764947696531659437340907413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222755692023688554752603706826250134267951558467764947696531659437340907413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222755692023688554752603706826250134267951558467764947696531659437340907413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH3)) = q11EdgeS004G027082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P01AtanDown ^ 2) 2 3 q11EdgeS004G027082P01AtanH3 q11EdgeS004G027082P01AtanH2 q11EdgeS004G027082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_21f26dd055b95364 : q11EdgeS004G027082P01AtanH1 = N3.frac (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanH1_exact : hsum (-q11EdgeS004G027082P01AtanDown ^ 2) 1 5 = q11EdgeS004G027082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge8 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (-2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P01AtanH1 = N3.frac (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21f26dd055b95364
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P01AtanH2 = N3.frac (1222755692023688554752603706826250134267951558467764947696531659437340907413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c6ddac2e9ea82c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2310900534100502273329 : Int) * (1222755692023688554752603706826250134267951558467764947696531659437340907413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2825666781771971148601835436267676040215251329655610856272455918950779456262819836767774208287877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH2) = N3.frac (-2825666781771971148601835436267676040215251329655610856272455918950779456262819836767774208287877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2825666781771971148601835436267676040215251329655610856272455918950779456262819836767774208287877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH2)) = N3.frac (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH2)) = q11EdgeS004G027082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P01AtanDown ^ 2) 1 4 q11EdgeS004G027082P01AtanH2 q11EdgeS004G027082P01AtanH1 q11EdgeS004G027082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84553d85e2a0b5a4 : q11EdgeS004G027082P01AtanH0 = N3.frac (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanH0_exact : hsum (-q11EdgeS004G027082P01AtanDown ^ 2) 0 6 = q11EdgeS004G027082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge8 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (-2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P01AtanH0 = N3.frac (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84553d85e2a0b5a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P01AtanH1 = N3.frac (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21f26dd055b95364
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2310900534100502273329 : Int) * (2464239359706879174017648235189565016325908471992278338432560601115713003820377015439753436203457403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5694612052498106824388202952192422825458056745361482856756841714852257347285941215727727612576459998216640041971114504587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH1) = N3.frac (-5694612052498106824388202952192422825458056745361482856756841714852257347285941215727727612576459998216640041971114504587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5694612052498106824388202952192422825458056745361482856756841714852257347285941215727727612576459998216640041971114504587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH1)) = N3.frac (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P01AtanDown ^ 2)) * q11EdgeS004G027082P01AtanH1)) = q11EdgeS004G027082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P01AtanDown ^ 2) 0 5 q11EdgeS004G027082P01AtanH1 q11EdgeS004G027082P01AtanH0 q11EdgeS004G027082P01AtanH1_exact hBridge33
theorem q11EdgeS004G027082P01AtanP0_exact : (q11EdgeS004G027082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e827a31d35e95d6f : q11EdgeS004G027082P01AtanP1 = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanP1_exact : (q11EdgeS004G027082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P01AtanP1 = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e827a31d35e95d6f
  have hBridge2 : q11EdgeS004G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge10 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2310900534100502273329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01AtanP0 * (q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2310900534100502273329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2310900534100502273329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P01AtanP0 * (q11EdgeS004G027082P01AtanDown ^ 2)) = q11EdgeS004G027082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01AtanDown ^ 2) 0 q11EdgeS004G027082P01AtanP0 q11EdgeS004G027082P01AtanP1 q11EdgeS004G027082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb0d837c1566c5bb : q11EdgeS004G027082P01AtanP2 = N3.frac (5340261278505986670218500822316297024742241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanP2_exact : (q11EdgeS004G027082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P01AtanP2 = N3.frac (5340261278505986670218500822316297024742241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb0d837c1566c5bb
  have hBridge2 : q11EdgeS004G027082P01AtanP1 = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e827a31d35e95d6f
  have hBridge3 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge10 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2310900534100502273329 : Int) * (2310900534100502273329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5340261278505986670218500822316297024742241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01AtanP1 * (q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (5340261278505986670218500822316297024742241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5340261278505986670218500822316297024742241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5340261278505986670218500822316297024742241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P01AtanP1 * (q11EdgeS004G027082P01AtanDown ^ 2)) = q11EdgeS004G027082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01AtanDown ^ 2) 1 q11EdgeS004G027082P01AtanP1 q11EdgeS004G027082P01AtanP2 q11EdgeS004G027082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc72f4360cbe2db5 : q11EdgeS004G027082P01AtanP3 = N3.frac (12340812640735715717065499112063300265176499685728488180753990289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanP3_exact : (q11EdgeS004G027082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P01AtanP3 = N3.frac (12340812640735715717065499112063300265176499685728488180753990289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc72f4360cbe2db5
  have hBridge2 : q11EdgeS004G027082P01AtanP2 = N3.frac (5340261278505986670218500822316297024742241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb0d837c1566c5bb
  have hBridge3 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge10 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5340261278505986670218500822316297024742241 : Int) * (2310900534100502273329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12340812640735715717065499112063300265176499685728488180753990289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01AtanP2 * (q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (12340812640735715717065499112063300265176499685728488180753990289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12340812640735715717065499112063300265176499685728488180753990289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12340812640735715717065499112063300265176499685728488180753990289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P01AtanP2 * (q11EdgeS004G027082P01AtanDown ^ 2)) = q11EdgeS004G027082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01AtanDown ^ 2) 2 q11EdgeS004G027082P01AtanP2 q11EdgeS004G027082P01AtanP3 q11EdgeS004G027082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dfbd8cd632052121 : q11EdgeS004G027082P01AtanP4 = N3.frac (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanP4_exact : (q11EdgeS004G027082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P01AtanP4 = N3.frac (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfbd8cd632052121
  have hBridge2 : q11EdgeS004G027082P01AtanP3 = N3.frac (12340812640735715717065499112063300265176499685728488180753990289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc72f4360cbe2db5
  have hBridge3 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge10 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12340812640735715717065499112063300265176499685728488180753990289 : Int) * (2310900534100502273329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01AtanP3 * (q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P01AtanP3 * (q11EdgeS004G027082P01AtanDown ^ 2)) = q11EdgeS004G027082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01AtanDown ^ 2) 3 q11EdgeS004G027082P01AtanP3 q11EdgeS004G027082P01AtanP4 q11EdgeS004G027082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9d2b232c4c3caff : q11EdgeS004G027082P01AtanP5 = N3.frac (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanP5_exact : (q11EdgeS004G027082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P01AtanP5 = N3.frac (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9d2b232c4c3caff
  have hBridge2 : q11EdgeS004G027082P01AtanP4 = N3.frac (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfbd8cd632052121
  have hBridge3 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge10 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28518390522710395328560053991692564446155107332401362267759651801104997815332489702081 : Int) * (2310900534100502273329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01AtanP4 * (q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P01AtanP4 * (q11EdgeS004G027082P01AtanDown ^ 2)) = q11EdgeS004G027082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01AtanDown ^ 2) 4 q11EdgeS004G027082P01AtanP4 q11EdgeS004G027082P01AtanP5 q11EdgeS004G027082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e42716776ed302fe : q11EdgeS004G027082P01AtanP6 = N3.frac (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanP6_exact : (q11EdgeS004G027082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P01AtanP6 = N3.frac (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e42716776ed302fe
  have hBridge2 : q11EdgeS004G027082P01AtanP5 = N3.frac (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9d2b232c4c3caff
  have hBridge3 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48071826823 : Int) * (48071826823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2310900534100502273329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P01AtanDown ^ 2) = (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanDown) := pow_two q11EdgeS004G027082P01AtanDown
  have hBridge10 : (q11EdgeS004G027082P01AtanDown ^ 2) = N3.frac (2310900534100502273329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65903163890618154771337137553691766048713335388578051667143564099393929051313205474752977558306622442097649 : Int) * (2310900534100502273329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P01AtanP5 * (q11EdgeS004G027082P01AtanDown ^ 2)) = N3.frac (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P01AtanP5 * (q11EdgeS004G027082P01AtanDown ^ 2)) = q11EdgeS004G027082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P01AtanDown ^ 2) 5 q11EdgeS004G027082P01AtanP5 q11EdgeS004G027082P01AtanP6 q11EdgeS004G027082P01AtanP5_exact hBridge19
def q11EdgeS004G027082P01AtanSeries : QI := ⟨((6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977 : Rat) / (45045 * 2 ^ 520)), ((6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082P01AtanShifted : QI := ⟨((7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G027082P01AtanPositive : QI := ⟨((3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901 : Rat) / (859165191650390625 * 2 ^ 520)), ((15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082P01AtanValue : QI := ⟨((1169281657265 : Rat) / 1099511627776), ((1169281657267 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9896d7220b2cb8bb : q11EdgeS004G027082P01AtanSeries.lo = N3.frac (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5f8fb2d3f5808da : q11EdgeS004G027082P01AtanSeries.hi = N3.frac (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanSeries_exact : atser q11EdgeS004G027082P01AtanRatio = q11EdgeS004G027082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P01AtanRatio q11EdgeS004G027082P01AtanDown q11EdgeS004G027082P01AtanUp q11EdgeS004G027082P01AtanH0 q11EdgeS004G027082P01AtanP6 q11EdgeS004G027082P01AtanSeries
    q11EdgeS004G027082P01AtanDown_exact q11EdgeS004G027082P01AtanUp_exact q11EdgeS004G027082P01AtanH0_exact q11EdgeS004G027082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P01AtanDown = N3.frac (48071826823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P01AtanUp = N3.frac (6008978353) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G027082P01AtanH0 = N3.frac (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84553d85e2a0b5a4
  have hBridge7 : q11EdgeS004G027082P01AtanP6 = N3.frac (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e42716776ed302fe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48071826823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48071826823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48071826823 : Int) * (8941801215518640156333371728038243721726972515407897989101477828698491752941068798175993421503101125927187850843598950043253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (429848719518102969723711492365938705711926025248769171338536183554567955028676760190445094034484321683028089673143043184543886575575219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanH0) = N3.frac (429848719518102969723711492365938705711926025248769171338536183554567955028676760190445094034484321683028089673143043184543886575575219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48071826823 : Int) * (152295656633742429241758427916456306326604317046830627060271772305254206328838320313616692800591552896501376357311069395906303521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7321130431592337196897142346800616269578762006719428685053882221573467699632226324882384705112028002797258206829804297940943047995587143783 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanP6) = N3.frac (7321130431592337196897142346800616269578762006719428685053882221573467699632226324882384705112028002797258206829804297940943047995587143783) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7321130431592337196897142346800616269578762006719428685053882221573467699632226324882384705112028002797258206829804297940943047995587143783 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7321130431592337196897142346800616269578762006719428685053882221573467699632226324882384705112028002797258206829804297940943047995587143783 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanP6) / (13 : Rat)) = N3.frac (7321130431592337196897142346800616269578762006719428685053882221573467699632226324882384705112028002797258206829804297940943047995587143783) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((429848719518102969723711492365938705711926025248769171338536183554567955028676760190445094034484321683028089673143043184543886575575219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7321130431592337196897142346800616269578762006719428685053882221573467699632226324882384705112028002797258206829804297940943047995587143783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanH0) - ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanP6) / (13 : Rat))) = N3.frac (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((429848719518102969723711492365938705711926025248769171338536183554567955028676760190445094034484321683028089673143043184543886575575219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7321130431592337196897142346800616269578762006719428685053882221573467699632226324882384705112028002797258206829804297940943047995587143783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6755517802198379287799064524508529366526616847872484695525025489158814778309720751237250393177229340909744846818121658915518284824928796774790692282732107291167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanH0) + ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanP6) / (13 : Rat))) = N3.frac (6755517802198379287799064524508529366526616847872484695525025489158814778309720751237250393177229340909744846818121658915518284824928796774790692282732107291167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6008978353 : Int) * 1099511627776 - (48071826823 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G027082P01AtanUp - q11EdgeS004G027082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6755517802198379287799064524508529366526616847872484695525025489158814778309720751237250393177229340909744846818121658915518284824928796774790692282732107291167 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanH0) + ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P01AtanUp - q11EdgeS004G027082P01AtanDown)) = N3.frac (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082P01AtanSeries.lo = N3.frac (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9896d7220b2cb8bb
  have hBridge52 : q11EdgeS004G027082P01AtanSeries.hi = N3.frac (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f8fb2d3f5808da
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanH0) - ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanP6) / (13 : Rat))) = q11EdgeS004G027082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanH0) + ((q11EdgeS004G027082P01AtanDown * q11EdgeS004G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P01AtanUp - q11EdgeS004G027082P01AtanDown)) = q11EdgeS004G027082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ed3f78b68ec4fe59 : q11EdgeS004G027082P01AtanShifted.lo = N3.frac (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_329e863175a95f18 : q11EdgeS004G027082P01AtanShifted.hi = N3.frac (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanShifted_exact : atanS q11EdgeS004G027082P01AtanReduced = q11EdgeS004G027082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P01AtanReduced q11EdgeS004G027082P01AtanRatio q11EdgeS004G027082P01AtanIndex q11EdgeS004G027082P01AtanSeries q11EdgeS004G027082P01AtanShifted
    q11EdgeS004G027082P01AtanIndex_exact q11EdgeS004G027082P01AtanRatio_exact q11EdgeS004G027082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P01AtanSeries.lo = N3.frac (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9896d7220b2cb8bb
  have hBridge9 : q11EdgeS004G027082P01AtanSeries.hi = N3.frac (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f8fb2d3f5808da
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6755517802198379237063630633573632592029420384544213947344204782593173990886316955733119234725900909474818840391767599530518911494385012044055369673313200874977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G027082P01AtanSeries.lo) = N3.frac (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6755517802338998451248048394571113413742650024114930298861369114649265503556045621212386735535548529322239842659016063027882046153254250839264233094353948269087 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G027082P01AtanSeries.hi) = N3.frac (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P01AtanShifted.lo = N3.frac (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed3f78b68ec4fe59
  have hBridge21 : q11EdgeS004G027082P01AtanShifted.hi = N3.frac (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_329e863175a95f18
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G027082P01AtanSeries.lo) = q11EdgeS004G027082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G027082P01AtanSeries.hi) = q11EdgeS004G027082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_92e00a1b360690e6 : q11EdgeS004G027082P01AtanPositive.lo = N3.frac (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06bcc88c52baa4b8 : q11EdgeS004G027082P01AtanPositive.hi = N3.frac (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P01AtanPositive_exact : atanP q11EdgeS004G027082P01AtanMagnitude = q11EdgeS004G027082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P01AtanMagnitude q11EdgeS004G027082P01AtanReduced q11EdgeS004G027082P01AtanShifted q11EdgeS004G027082P01AtanPositive
    q11EdgeS004G027082P01AtanReduced_exact q11EdgeS004G027082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P01AtanMagnitude = N3.frac (4794012707658602847863) (2664861017575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt7 : (1 : Int) * 2664861017575000000000 < (4794012707658602847863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2129151690083602847862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082P01AtanShifted.lo = N3.frac (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed3f78b68ec4fe59
  have hBridge24 : q11EdgeS004G027082P01AtanShifted.hi = N3.frac (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_329e863175a95f18
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1496146962007194288837940502141914263480773089592487686019103839739315213201651673342890296121222749006197617459184105365220514979113643450254081021492119601875344456644626531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P01AtanShifted.hi) = N3.frac (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7480734810022560950878866656532308774772820154124125610590484257156471284976381281149001394283546632272222737738611750570319561472393944101746675459274451701967559899935069713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P01AtanShifted.lo) = N3.frac (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082P01AtanPositive.lo = N3.frac (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92e00a1b360690e6
  have hBridge46 : q11EdgeS004G027082P01AtanPositive.hi = N3.frac (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06bcc88c52baa4b8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P01AtanShifted.hi) = q11EdgeS004G027082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P01AtanShifted.lo) = q11EdgeS004G027082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082P01AtanValue_exact : atanI q11EdgeS004G027082P01AtanArgument = q11EdgeS004G027082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P01AtanArgument q11EdgeS004G027082P01AtanMagnitude q11EdgeS004G027082P01AtanPositive q11EdgeS004G027082P01AtanValue
    q11EdgeS004G027082P01AtanMagnitude_exact q11EdgeS004G027082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P01AtanArgument = N3.frac (4794012707658602847863) (2664861017575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt7 : (0 : Int) * 2664861017575000000000 ≤ (4794012707658602847863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4794012707658602847863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P01AtanPositive.lo = N3.frac (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92e00a1b360690e6
  have hBridge10 : q11EdgeS004G027082P01AtanPositive.hi = N3.frac (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06bcc88c52baa4b8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1169281657265 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1958309858378703668796020554475613877028146892217328734560757442548024474213758964833176492829817403853427281391822763895503025456008792538654156896576418234081172486331826176 rfl
  have hInt13 : (3136127633684905097156653223431165427905113473193897625558452625595208217635288657178830893418754721291137747740386513516825328112832775631166673374230869226821639489784575901 : Int) * 1099511627776 < ((1169281657265 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 990687740274930541898862043396370199203825927062868334284739750969782462967212341661161533346589651323806532338696104076700800966179358063089513608692420165918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P01AtanPositive.lo) = N3.frac (1169281657265) 1099511627776 := root129_rdn_cert (1169281657265 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1169281657267 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9791554709163065606170309704471636656014442625268912206657843318319724887306885618838540733070154329383086381280354069776078475057555972088150256065033147005000089241839992831 rfl
  have hInt17 : (15680638168437935979167826911299430537423984724754600549203097389998150795929457801297549726845865001876812538913651520219340499330601123004662192179895196206560951594842663407 : Int) * 1099511627776 ≤ (1169281657267 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4953433284105105447304103284888283725145421471132073137569642649269309798597970913633149397811880946503082687372240270084940657053384780920568096461311044994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G027082P01AtanPositive.hi) = N3.frac (1169281657267) 1099511627776 := root129_rup_cert (1169281657267 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P01AtanValue.lo = N3.frac (1169281657265) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G027082P01AtanValue.hi = N3.frac (1169281657267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1169281657265 : Int) * 1099511627776 = (1169281657265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P01AtanPositive.lo) = q11EdgeS004G027082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1169281657267 : Int) * 1099511627776 = (1169281657267 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P01AtanPositive.hi) = q11EdgeS004G027082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P01 : EV := ⟨⟨((313205371861 : Rat) / 1099511627776), ((156602685933 : Rat) / 549755813888)⟩, ⟨((648260340275 : Rat) / 1099511627776), ((1296520680553 : Rat) / 2199023255552)⟩, ⟨((1169281657265 : Rat) / 1099511627776), ((1169281657267 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G027082P01AtU_exact : edge q11EdgeS004G027082P01U q11EdgeS004G027082Y = q11EdgeS004G027082P01 := by
  refine q11Edge082_exact q11EdgeS004G027082P01U q11EdgeS004G027082Y q11EdgeS004G027082P01LogArgument q11EdgeS004G027082P01AtanArgument q11EdgeS004G027082P01LogValue q11EdgeS004G027082P01AtanValue q11EdgeS004G027082P01
    q11EdgeS004G027082P01LogArgument_exact q11EdgeS004G027082P01AtanArgument_exact q11EdgeS004G027082P01LogValue_exact q11EdgeS004G027082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P01U = N3.frac (4794012707658602847863) (3041674204762751622500) := rfl
  have hBridge5 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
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
  have hInt17 : 0 < (3041674204762751622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3041674204762751622499 rfl
  have hInt18 : (0 : Int) * 3041674204762751622500 ≤ (4794012707658602847863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4794012707658602847863 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P01LogValue.lo = N3.frac (648260340275) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G027082P01LogValue.hi = N3.frac (1296520680553) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (648260340275 : Int) * (1099511627776 : Int) = (648260340275 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.lo) = N3.frac (648260340275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1296520680553 : Int) * (2199023255552 : Int) = (1296520680553 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.hi) = N3.frac (1296520680553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P01AtanValue.lo = N3.frac (1169281657265) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G027082P01AtanValue.hi = N3.frac (1169281657267) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((648260340275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-451251287501 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.lo) - (1 : Rat)) = N3.frac (-451251287501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4794012707658602847863 : Int) * (-451251287501 : Int) * (3344356156042963368347760066560000 : Int) = (-2163304406627099658257003976460363 : Int) * 3041674204762751622500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2163304406627099658257003976460363) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (1169281657265 : Int) * (10451112987634260526086750208 : Int) = (9737415959409344660726171875 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.lo) = N3.frac (9737415959409344660726171875) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2163304406627099658257003976460363 : Int) * 10451112987634260526086750208 + (9737415959409344660726171875 : Int) * 3344356156042963368347760066560000) * (3344356156042963368347760066560000 : Int) = (952668700383890633175371023539637 : Int) * 3344356156042963368347760066560000 * 10451112987634260526086750208 := rfl
  have hBridge57 : ((q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.lo)) = N3.frac (952668700383890633175371023539637) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1296520680553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-902502574999 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.hi) - (1 : Rat)) = N3.frac (-902502574999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4794012707658602847863 : Int) * (-902502574999 : Int) * (6688712312085926736695520133120000 : Int) = (-4326608813239817278391032144377137 : Int) * 3041674204762751622500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.hi) - (1 : Rat))) = N3.frac (-4326608813239817278391032144377137) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (1169281657267 : Int) * (10451112987634260526086750208 : Int) = (9737415959426000042086015625 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.hi) = N3.frac (9737415959426000042086015625) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4326608813239817278391032144377137 : Int) * 10451112987634260526086750208 + (9737415959426000042086015625 : Int) * 6688712312085926736695520133120000) * (6688712312085926736695520133120000 : Int) = (1905337400792822748544017855622863 : Int) * 6688712312085926736695520133120000 * 10451112987634260526086750208 := rfl
  have hBridge77 : ((q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.hi)) = N3.frac (1905337400792822748544017855622863) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3344356156042963368347760066560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (313205371861 : Int) * 3344356156042963368347760066560000 ≤ (952668700383890633175371023539637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1277142094850192951478580057997312 rfl
  have hInt80 : (952668700383890633175371023539637 : Int) * 1099511627776 < ((313205371861 : Int)+1) * 3344356156042963368347760066560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067214061192770416869180008562687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.lo))) = N3.frac (313205371861) 1099511627776 := root129_rdn_cert (313205371861 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6688712312085926736695520133120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((313205371866 : Int)-1) * 6688712312085926736695520133120000 < (1905337400792822748544017855622863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3332835789609081849659148822642687 rfl
  have hInt84 : (1905337400792822748544017855622863 : Int) * 1099511627776 ≤ (313205371866 : Int) * 6688712312085926736695520133120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3355876522476844887036371310477312 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.hi))) = N3.frac (313205371866) 1099511627776 := root129_rup_cert (313205371866 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P01.g.lo = N3.frac (313205371861) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (313205371861 : Int) * 1099511627776 = (313205371861 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.lo))) = q11EdgeS004G027082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P01.g.hi = N3.frac (156602685933) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (313205371866 : Int) * 549755813888 = (156602685933 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P01AtanValue.hi))) = q11EdgeS004G027082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P01.l.lo = N3.frac (648260340275) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (648260340275 : Int) * 1099511627776 = (648260340275 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.lo) = q11EdgeS004G027082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P01.l.hi = N3.frac (1296520680553) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1296520680553 : Int) * 2199023255552 = (1296520680553 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P01LogValue.hi) = q11EdgeS004G027082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P01.a.lo = N3.frac (1169281657265) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1169281657265 : Int) * 1099511627776 = (1169281657265 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G027082P01AtanValue.lo = q11EdgeS004G027082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P01.a.hi = N3.frac (1169281657267) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1169281657267 : Int) * 1099511627776 = (1169281657267 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G027082P01AtanValue.hi = q11EdgeS004G027082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P01_exact : edge (q11EdgeS004G027082X - pinnedEdge 1) q11EdgeS004G027082Y = q11EdgeS004G027082P01 := by
  rw [q11EdgeS004G027082P01U_exact]
  exact q11EdgeS004G027082P01AtU_exact

end Li2Lean.P0.Q11Data
end
