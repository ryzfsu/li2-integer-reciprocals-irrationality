/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082P07U : Rat := ((199053784996609994387 : Rat) / 157163554739170330625)
def q11EdgeS002G019082P07LogArgument : Rat := ((40370967510177127295409092353056171505769 : Rat) / 24700382938252188891132860176271812890625)
def q11EdgeS002G019082P07AtanArgument : Rat := ((199053784996609994387 : Rat) / 27359791459375000000)
theorem q11EdgeS002G019082P07U_exact : q11EdgeS002G019082X - pinnedEdge 7 = q11EdgeS002G019082P07U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (36 : Int) * 1257308437913362645000) * (157163554739170330625 : Int) = (199053784996609994387 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 7) = N3.frac (199053784996609994387) (157163554739170330625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P07U = N3.frac (199053784996609994387) (157163554739170330625) := rfl
  have hInt9 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199053784996609994387 : Int) * 157163554739170330625 = (199053784996609994387 : Int) * 157163554739170330625 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 7) = q11EdgeS002G019082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P07LogArgument_exact : q11EdgeS002G019082P07U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P07LogArgument := by
  have hBridge1 : q11EdgeS002G019082P07U = N3.frac (199053784996609994387) (157163554739170330625) := rfl
  have hInt2 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199053784996609994387 : Int) * (199053784996609994387 : Int) * (24700382938252188891132860176271812890625 : Int) = (39622409321476638103133701728056171505769 : Int) * 157163554739170330625 * 157163554739170330625 := rfl
  have hBridge6 : (q11EdgeS002G019082P07U * q11EdgeS002G019082P07U) = N3.frac (39622409321476638103133701728056171505769) (24700382938252188891132860176271812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07U ^ 2) = (q11EdgeS002G019082P07U * q11EdgeS002G019082P07U) := pow_two q11EdgeS002G019082P07U
  have hBridge8 : (q11EdgeS002G019082P07U ^ 2) = N3.frac (39622409321476638103133701728056171505769) (24700382938252188891132860176271812890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39622409321476638103133701728056171505769 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 24700382938252188891132860176271812890625) * (24700382938252188891132860176271812890625 : Int) = (40370967510177127295409092353056171505769 : Int) * 24700382938252188891132860176271812890625 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P07U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (40370967510177127295409092353056171505769) (24700382938252188891132860176271812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P07LogArgument = N3.frac (40370967510177127295409092353056171505769) (24700382938252188891132860176271812890625) := rfl
  have hInt23 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40370967510177127295409092353056171505769 : Int) * 24700382938252188891132860176271812890625 = (40370967510177127295409092353056171505769 : Int) * 24700382938252188891132860176271812890625 := rfl
  have hBridge26 : ((q11EdgeS002G019082P07U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P07AtanArgument_exact : q11EdgeS002G019082P07U / q11EdgeS002G019082Y = q11EdgeS002G019082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P07U = N3.frac (199053784996609994387) (157163554739170330625) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27359791459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199053784996609994387 : Int) * 251461687582672529 * (27359791459375000000 : Int) = (199053784996609994387 : Int) * 157163554739170330625 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P07U / q11EdgeS002G019082Y) = N3.frac (199053784996609994387) (27359791459375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P07AtanArgument = N3.frac (199053784996609994387) (27359791459375000000) := rfl
  have hInt10 : (27359791459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27359791459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199053784996609994387 : Int) * 27359791459375000000 = (199053784996609994387 : Int) * 27359791459375000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P07U / q11EdgeS002G019082Y) = q11EdgeS002G019082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P07LogK : Int := 1
def q11EdgeS002G019082P07LogDown : Rat := ((112316953529 : Rat) / 137438953472)
def q11EdgeS002G019082P07LogUp : Rat := ((898535628233 : Rat) / 1099511627776)
def q11EdgeS002G019082P07LogY : Rat := ((-25121999943 : Rat) / 249755907001)
theorem q11EdgeS002G019082P07LogK_exact : logRed q11EdgeS002G019082P07LogArgument = q11EdgeS002G019082P07LogK := by
  have hBridge1 : q11EdgeS002G019082P07LogArgument = N3.frac (40370967510177127295409092353056171505769) (24700382938252188891132860176271812890625) := rfl
  have hInt2 : (24700382938252188891132860176271812890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2016416738482159843379133003330374707296 : Int) * 40370967510177127295409092353056171505769 + (3295685530047933741700164170503464189793 : Int) * 24700382938252188891132860176271812890625 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P07LogArgument.num = (40370967510177127295409092353056171505769 : Int) ∧ q11EdgeS002G019082P07LogArgument.den = (24700382938252188891132860176271812890625 : Nat) := N3.canonical hInt2 (-2016416738482159843379133003330374707296) (3295685530047933741700164170503464189793) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40370967510177127295409092353056171505769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40370967510177127295409092353056171505769 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40370967510177127295409092353056171505769 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24700382938252188891132860176271812890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24700382938252188891132860176271812890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24700382938252188891132860176271812890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40370967510177127295409092353056171505769 : Int) * 1 * (24700382938252188891132860176271812890625 : Int) = (40370967510177127295409092353056171505769 : Int) * 24700382938252188891132860176271812890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P07LogArgument / pow2z (0 : Int)) = N3.frac (40370967510177127295409092353056171505769) (24700382938252188891132860176271812890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24700382938252188891132860176271812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24700382938252188891132860176271812890624 rfl
  have hInt41 : (4 : Int) * 24700382938252188891132860176271812890625 < (40370967510177127295409092353056171505769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22311370777522626321695836354081262954806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40370967510177127295409092353056171505769 : Int) - (Nat.log2 24700382938252188891132860176271812890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G019082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G019082P07LogDown_exact : rdn (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK) = q11EdgeS002G019082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogArgument = N3.frac (40370967510177127295409092353056171505769) (24700382938252188891132860176271812890625) := rfl
  have hInt10 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49400765876504377782265720352543625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40370967510177127295409092353056171505769 : Int) * 1 * (49400765876504377782265720352543625781250 : Int) = (40370967510177127295409092353056171505769 : Int) * 24700382938252188891132860176271812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK) = N3.frac (40370967510177127295409092353056171505769) (49400765876504377782265720352543625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49400765876504377782265720352543625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898535628232 : Int) * 49400765876504377782265720352543625781250 ≤ (40370967510177127295409092353056171505769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20053859972419599608689910128121608389744 rfl
  have hInt18 : (40370967510177127295409092353056171505769 : Int) * 1099511627776 < ((898535628232 : Int)+1) * 49400765876504377782265720352543625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29346905904084778173575810224422017391505 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK)) = N3.frac (898535628232) 1099511627776 := root129_rdn_cert (898535628232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P07LogDown = N3.frac (112316953529) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898535628232 : Int) * 137438953472 = (112316953529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK)) = q11EdgeS002G019082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P07LogUp_exact : rup (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK) = q11EdgeS002G019082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogArgument = N3.frac (40370967510177127295409092353056171505769) (24700382938252188891132860176271812890625) := rfl
  have hInt10 : (24700382938252188891132860176271812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49400765876504377782265720352543625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40370967510177127295409092353056171505769 : Int) * 1 * (49400765876504377782265720352543625781250 : Int) = (40370967510177127295409092353056171505769 : Int) * 24700382938252188891132860176271812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK) = N3.frac (40370967510177127295409092353056171505769) (49400765876504377782265720352543625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49400765876504377782265720352543625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898535628233 : Int)-1) * 49400765876504377782265720352543625781250 < (40370967510177127295409092353056171505769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20053859972419599608689910128121608389743 rfl
  have hInt18 : (40370967510177127295409092353056171505769 : Int) * 1099511627776 ≤ (898535628233 : Int) * 49400765876504377782265720352543625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29346905904084778173575810224422017391506 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK)) = N3.frac (898535628233) 1099511627776 := root129_rup_cert (898535628233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P07LogUp = N3.frac (898535628233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898535628233 : Int) * 1099511627776 = (898535628233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P07LogArgument / pow2z q11EdgeS002G019082P07LogK)) = q11EdgeS002G019082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P07LogY_exact : logCoordinate q11EdgeS002G019082P07LogDown = q11EdgeS002G019082P07LogY := by
  have hBridge1 : q11EdgeS002G019082P07LogDown = N3.frac (112316953529) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((112316953529 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-25121999943 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P07LogDown - (1 : Rat)) = N3.frac (-25121999943) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((112316953529 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (249755907001 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P07LogDown + (1 : Rat)) = N3.frac (249755907001) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25121999943 : Int) * 137438953472 * (249755907001 : Int) = (-25121999943 : Int) * 137438953472 * (249755907001 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P07LogDown - (1 : Rat)) / (q11EdgeS002G019082P07LogDown + (1 : Rat))) = N3.frac (-25121999943) (249755907001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P07LogDown = ((q11EdgeS002G019082P07LogDown - (1 : Rat)) / (q11EdgeS002G019082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P07LogDown = N3.frac (-25121999943) (249755907001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt23 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25121999943 : Int) * 249755907001 = (-25121999943 : Int) * 249755907001 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P07LogDown = q11EdgeS002G019082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P07LogH0 : Rat := ((364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092 : Rat) / 363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385)
def q11EdgeS002G019082P07LogH1 : Rat := ((5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129 : Rat) / 17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155)
def q11EdgeS002G019082P07LogH2 : Rat := ((18825102642214337483594460364379888053220877080949106646916045230598752 : Rat) / 93444843468782710203844505479106566023400598635654985334245584120170385)
def q11EdgeS002G019082P07LogH3 : Rat := ((43140782297110774481277129809423866632702585815 : Rat) / 299608271735442635381879226056539471372657356077)
def q11EdgeS002G019082P07LogH4 : Rat := ((691838177831038596983252 : Rat) / 6175423295107323920586099)
def q11EdgeS002G019082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P07LogP1 : Rat := ((631114881136092003249 : Rat) / 62378013081892160814001)
def q11EdgeS002G019082P07LogP2 : Rat := ((398305993191423537889609530086325826556001 : Rat) / 3891016516044709550414015922812200926917628001)
def q11EdgeS002G019082P07LogP3 : Rat := ((251376839548798336855303293714305258525966828589012898572447249 : Rat) / 242713879139695351178816897348328742917923632819883078790248270442001)
def q11EdgeS002G019082P07LogP4 : Rat := ((158647664212206333722031067384769543523337422955995935977217284909636767472789112001 : Rat) / 15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001)
def q11EdgeS002G019082P07LogP5 : Rat := ((100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249 : Rat) / 944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001)
def q11EdgeS002G019082P07LogP6 : Rat := ((63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001 : Rat) / 58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001)
theorem q11EdgeS002G019082P07LogH6_exact : hsum (q11EdgeS002G019082P07LogY ^ 2) 6 0 = q11EdgeS002G019082P07LogH6 := by
  have hBridge1 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt2 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge6 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge8 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P07LogH5_exact : hsum (q11EdgeS002G019082P07LogY ^ 2) 5 1 = q11EdgeS002G019082P07LogH5 := by
  have hBridge1 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt2 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge6 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge8 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631114881136092003249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62378013081892160814001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH6)) = q11EdgeS002G019082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 5 0 q11EdgeS002G019082P07LogH6 q11EdgeS002G019082P07LogH5 q11EdgeS002G019082P07LogH6_exact hBridge32
theorem q11EdgeS002G019082P07LogH4_exact : hsum (q11EdgeS002G019082P07LogY ^ 2) 4 2 = q11EdgeS002G019082P07LogH4 := by
  have hBridge1 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt2 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge6 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge8 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogH4 = N3.frac (691838177831038596983252) (6175423295107323920586099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (686158143900813768954011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631114881136092003249 : Int) * (1 : Int) * (686158143900813768954011 : Int) = (631114881136092003249 : Int) * 62378013081892160814001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH5) = N3.frac (631114881136092003249) (686158143900813768954011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (686158143900813768954011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6175423295107323920586099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 686158143900813768954011 + (631114881136092003249 : Int) * 9) * (6175423295107323920586099 : Int) = (691838177831038596983252 : Int) * 9 * 686158143900813768954011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH5)) = N3.frac (691838177831038596983252) (6175423295107323920586099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6175423295107323920586099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6175423295107323920586099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (691838177831038596983252 : Int) * 6175423295107323920586099 = (691838177831038596983252 : Int) * 6175423295107323920586099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH5)) = q11EdgeS002G019082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 4 1 q11EdgeS002G019082P07LogH5 q11EdgeS002G019082P07LogH4 q11EdgeS002G019082P07LogH5_exact hBridge32
theorem q11EdgeS002G019082P07LogH3_exact : hsum (q11EdgeS002G019082P07LogY ^ 2) 3 3 = q11EdgeS002G019082P07LogH3 := by
  have hBridge1 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt2 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge6 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge8 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogH3 = N3.frac (43140782297110774481277129809423866632702585815) (299608271735442635381879226056539471372657356077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P07LogH4 = N3.frac (691838177831038596983252) (6175423295107323920586099) := rfl
  have hInt19 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6175423295107323920586099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42801181676491805054554175150934210196093908011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631114881136092003249 : Int) * (691838177831038596983252 : Int) * (42801181676491805054554175150934210196093908011 : Int) = (48514374374138489531850665498522348086953972 : Int) * 62378013081892160814001 * 6175423295107323920586099 := rfl
  have hBridge23 : ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH4) = N3.frac (48514374374138489531850665498522348086953972) (42801181676491805054554175150934210196093908011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42801181676491805054554175150934210196093908011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299608271735442635381879226056539471372657356077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42801181676491805054554175150934210196093908011 + (48514374374138489531850665498522348086953972 : Int) * 7) * (299608271735442635381879226056539471372657356077 : Int) = (43140782297110774481277129809423866632702585815 : Int) * 7 * 42801181676491805054554175150934210196093908011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH4)) = N3.frac (43140782297110774481277129809423866632702585815) (299608271735442635381879226056539471372657356077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299608271735442635381879226056539471372657356077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299608271735442635381879226056539471372657356077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43140782297110774481277129809423866632702585815 : Int) * 299608271735442635381879226056539471372657356077 = (43140782297110774481277129809423866632702585815 : Int) * 299608271735442635381879226056539471372657356077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH4)) = q11EdgeS002G019082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 3 2 q11EdgeS002G019082P07LogH4 q11EdgeS002G019082P07LogH3 q11EdgeS002G019082P07LogH4_exact hBridge32
theorem q11EdgeS002G019082P07LogH2_exact : hsum (q11EdgeS002G019082P07LogY ^ 2) 2 4 = q11EdgeS002G019082P07LogH2 := by
  have hBridge1 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt2 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge6 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge8 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogH2 = N3.frac (18825102642214337483594460364379888053220877080949106646916045230598752) (93444843468782710203844505479106566023400598635654985334245584120170385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P07LogH3 = N3.frac (43140782297110774481277129809423866632702585815) (299608271735442635381879226056539471372657356077) := rfl
  have hInt19 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299608271735442635381879226056539471372657356077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18688968693756542040768901095821313204680119727130997066849116824034077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631114881136092003249 : Int) * (43140782297110774481277129809423866632702585815 : Int) * (18688968693756542040768901095821313204680119727130997066849116824034077 : Int) = (27226789691559088565111853711714969708151470763621916013385681312935 : Int) * 62378013081892160814001 * 299608271735442635381879226056539471372657356077 := rfl
  have hBridge23 : ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH3) = N3.frac (27226789691559088565111853711714969708151470763621916013385681312935) (18688968693756542040768901095821313204680119727130997066849116824034077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18688968693756542040768901095821313204680119727130997066849116824034077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93444843468782710203844505479106566023400598635654985334245584120170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18688968693756542040768901095821313204680119727130997066849116824034077 + (27226789691559088565111853711714969708151470763621916013385681312935 : Int) * 5) * (93444843468782710203844505479106566023400598635654985334245584120170385 : Int) = (18825102642214337483594460364379888053220877080949106646916045230598752 : Int) * 5 * 18688968693756542040768901095821313204680119727130997066849116824034077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH3)) = N3.frac (18825102642214337483594460364379888053220877080949106646916045230598752) (93444843468782710203844505479106566023400598635654985334245584120170385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93444843468782710203844505479106566023400598635654985334245584120170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93444843468782710203844505479106566023400598635654985334245584120170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18825102642214337483594460364379888053220877080949106646916045230598752 : Int) * 93444843468782710203844505479106566023400598635654985334245584120170385 = (18825102642214337483594460364379888053220877080949106646916045230598752 : Int) * 93444843468782710203844505479106566023400598635654985334245584120170385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH3)) = q11EdgeS002G019082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 2 3 q11EdgeS002G019082P07LogH3 q11EdgeS002G019082P07LogH2 q11EdgeS002G019082P07LogH3_exact hBridge32
theorem q11EdgeS002G019082P07LogH1_exact : hsum (q11EdgeS002G019082P07LogY ^ 2) 1 5 = q11EdgeS002G019082P07LogH1 := by
  have hBridge1 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt2 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge6 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge8 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogH1 = N3.frac (5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129) (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P07LogH2 = N3.frac (18825102642214337483594460364379888053220877080949106646916045230598752) (93444843468782710203844505479106566023400598635654985334245584120170385) := rfl
  have hInt19 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93444843468782710203844505479106566023400598635654985334245584120170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5828903668331093139855349950433742350248543712239778355875330845252068408868697115084413560385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631114881136092003249 : Int) * (18825102642214337483594460364379888053220877080949106646916045230598752 : Int) * (5828903668331093139855349950433742350248543712239778355875330845252068408868697115084413560385 : Int) = (11880802416415833107399549406496549471609404954468014697139884360495694850581388311399345248 : Int) * 62378013081892160814001 * 93444843468782710203844505479106566023400598635654985334245584120170385 := rfl
  have hBridge23 : ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH2) = N3.frac (11880802416415833107399549406496549471609404954468014697139884360495694850581388311399345248) (5828903668331093139855349950433742350248543712239778355875330845252068408868697115084413560385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5828903668331093139855349950433742350248543712239778355875330845252068408868697115084413560385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5828903668331093139855349950433742350248543712239778355875330845252068408868697115084413560385 + (11880802416415833107399549406496549471609404954468014697139884360495694850581388311399345248 : Int) * 3) * (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 : Int) = (5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129 : Int) * 3 * 5828903668331093139855349950433742350248543712239778355875330845252068408868697115084413560385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH2)) = N3.frac (5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129) (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129 : Int) * 17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 = (5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129 : Int) * 17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH2)) = q11EdgeS002G019082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 1 4 q11EdgeS002G019082P07LogH2 q11EdgeS002G019082P07LogH1 q11EdgeS002G019082P07LogH2_exact hBridge32
theorem q11EdgeS002G019082P07LogH0_exact : hsum (q11EdgeS002G019082P07LogY ^ 2) 0 6 = q11EdgeS002G019082P07LogH0 := by
  have hBridge1 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt2 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge6 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge8 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P07LogH0 = N3.frac (364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092) (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P07LogH1 = N3.frac (5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129) (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155) := rfl
  have hInt19 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631114881136092003249 : Int) * (5864546075580340639177548598653231998663371927103182399966750498333555493420441280018611596129 : Int) * (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) = (1233734099802340504001930813179409651225865726339637337012310611682329066616040228234243409359826834589952314607707 : Int) * 62378013081892160814001 * 17486711004993279419566049851301227050745631136719335067625992535756205226606091345253240681155 := rfl
  have hBridge23 : ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH1) = N3.frac (1233734099802340504001930813179409651225865726339637337012310611682329066616040228234243409359826834589952314607707) (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 + (1233734099802340504001930813179409651225865726339637337012310611682329066616040228234243409359826834589952314607707 : Int) * 1) * (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) = (364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092 : Int) * 1 * 363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH1)) = N3.frac (364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092) (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092 : Int) * 363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 = (364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092 : Int) * 363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P07LogY ^ 2) * q11EdgeS002G019082P07LogH1)) = q11EdgeS002G019082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 0 5 q11EdgeS002G019082P07LogH1 q11EdgeS002G019082P07LogH0 q11EdgeS002G019082P07LogH1_exact hBridge32
theorem q11EdgeS002G019082P07LogP0_exact : (q11EdgeS002G019082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P07LogP0 := by
  have hBridge1 : q11EdgeS002G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P07LogP1_exact : (q11EdgeS002G019082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P07LogP1 := by
  have hBridge1 : q11EdgeS002G019082P07LogP1 = N3.frac (631114881136092003249) (62378013081892160814001) := rfl
  have hBridge2 : q11EdgeS002G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt4 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge8 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge10 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (631114881136092003249 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 1 * 62378013081892160814001 := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogP0 * (q11EdgeS002G019082P07LogY ^ 2)) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631114881136092003249 : Int) * 62378013081892160814001 = (631114881136092003249 : Int) * 62378013081892160814001 := rfl
  have hBridge19 : (q11EdgeS002G019082P07LogP0 * (q11EdgeS002G019082P07LogY ^ 2)) = q11EdgeS002G019082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 0 q11EdgeS002G019082P07LogP0 q11EdgeS002G019082P07LogP1 q11EdgeS002G019082P07LogP0_exact hBridge19
theorem q11EdgeS002G019082P07LogP2_exact : (q11EdgeS002G019082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P07LogP2 := by
  have hBridge1 : q11EdgeS002G019082P07LogP2 = N3.frac (398305993191423537889609530086325826556001) (3891016516044709550414015922812200926917628001) := rfl
  have hBridge2 : q11EdgeS002G019082P07LogP1 = N3.frac (631114881136092003249) (62378013081892160814001) := rfl
  have hBridge3 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt4 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge8 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge10 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge9.trans hBridge8
  have hInt11 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3891016516044709550414015922812200926917628001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (631114881136092003249 : Int) * (631114881136092003249 : Int) * (3891016516044709550414015922812200926917628001 : Int) = (398305993191423537889609530086325826556001 : Int) * 62378013081892160814001 * 62378013081892160814001 := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogP1 * (q11EdgeS002G019082P07LogY ^ 2)) = N3.frac (398305993191423537889609530086325826556001) (3891016516044709550414015922812200926917628001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3891016516044709550414015922812200926917628001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3891016516044709550414015922812200926917628001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398305993191423537889609530086325826556001 : Int) * 3891016516044709550414015922812200926917628001 = (398305993191423537889609530086325826556001 : Int) * 3891016516044709550414015922812200926917628001 := rfl
  have hBridge19 : (q11EdgeS002G019082P07LogP1 * (q11EdgeS002G019082P07LogY ^ 2)) = q11EdgeS002G019082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 1 q11EdgeS002G019082P07LogP1 q11EdgeS002G019082P07LogP2 q11EdgeS002G019082P07LogP1_exact hBridge19
theorem q11EdgeS002G019082P07LogP3_exact : (q11EdgeS002G019082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P07LogP3 := by
  have hBridge1 : q11EdgeS002G019082P07LogP3 = N3.frac (251376839548798336855303293714305258525966828589012898572447249) (242713879139695351178816897348328742917923632819883078790248270442001) := rfl
  have hBridge2 : q11EdgeS002G019082P07LogP2 = N3.frac (398305993191423537889609530086325826556001) (3891016516044709550414015922812200926917628001) := rfl
  have hBridge3 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt4 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge8 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge10 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge9.trans hBridge8
  have hInt11 : (3891016516044709550414015922812200926917628001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242713879139695351178816897348328742917923632819883078790248270442001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398305993191423537889609530086325826556001 : Int) * (631114881136092003249 : Int) * (242713879139695351178816897348328742917923632819883078790248270442001 : Int) = (251376839548798336855303293714305258525966828589012898572447249 : Int) * 3891016516044709550414015922812200926917628001 * 62378013081892160814001 := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogP2 * (q11EdgeS002G019082P07LogY ^ 2)) = N3.frac (251376839548798336855303293714305258525966828589012898572447249) (242713879139695351178816897348328742917923632819883078790248270442001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242713879139695351178816897348328742917923632819883078790248270442001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242713879139695351178816897348328742917923632819883078790248270442001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251376839548798336855303293714305258525966828589012898572447249 : Int) * 242713879139695351178816897348328742917923632819883078790248270442001 = (251376839548798336855303293714305258525966828589012898572447249 : Int) * 242713879139695351178816897348328742917923632819883078790248270442001 := rfl
  have hBridge19 : (q11EdgeS002G019082P07LogP2 * (q11EdgeS002G019082P07LogY ^ 2)) = q11EdgeS002G019082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 2 q11EdgeS002G019082P07LogP2 q11EdgeS002G019082P07LogP3 q11EdgeS002G019082P07LogP2_exact hBridge19
theorem q11EdgeS002G019082P07LogP4_exact : (q11EdgeS002G019082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P07LogP4 := by
  have hBridge1 : q11EdgeS002G019082P07LogP4 = N3.frac (158647664212206333722031067384769543523337422955995935977217284909636767472789112001) (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001) := rfl
  have hBridge2 : q11EdgeS002G019082P07LogP3 = N3.frac (251376839548798336855303293714305258525966828589012898572447249) (242713879139695351178816897348328742917923632819883078790248270442001) := rfl
  have hBridge3 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt4 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge8 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge10 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge9.trans hBridge8
  have hInt11 : (242713879139695351178816897348328742917923632819883078790248270442001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (251376839548798336855303293714305258525966828589012898572447249 : Int) * (631114881136092003249 : Int) * (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 : Int) = (158647664212206333722031067384769543523337422955995935977217284909636767472789112001 : Int) * 242713879139695351178816897348328742917923632819883078790248270442001 * 62378013081892160814001 := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogP3 * (q11EdgeS002G019082P07LogY ^ 2)) = N3.frac (158647664212206333722031067384769543523337422955995935977217284909636767472789112001) (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158647664212206333722031067384769543523337422955995935977217284909636767472789112001 : Int) * 15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 = (158647664212206333722031067384769543523337422955995935977217284909636767472789112001 : Int) * 15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 := rfl
  have hBridge19 : (q11EdgeS002G019082P07LogP3 * (q11EdgeS002G019082P07LogY ^ 2)) = q11EdgeS002G019082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 3 q11EdgeS002G019082P07LogP3 q11EdgeS002G019082P07LogP4 q11EdgeS002G019082P07LogP3_exact hBridge19
theorem q11EdgeS002G019082P07LogP5_exact : (q11EdgeS002G019082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P07LogP5 := by
  have hBridge1 : q11EdgeS002G019082P07LogP5 = N3.frac (100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249) (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001) := rfl
  have hBridge2 : q11EdgeS002G019082P07LogP4 = N3.frac (158647664212206333722031067384769543523337422955995935977217284909636767472789112001) (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001) := rfl
  have hBridge3 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt4 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge8 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge10 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge9.trans hBridge8
  have hInt11 : (15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158647664212206333722031067384769543523337422955995935977217284909636767472789112001 : Int) * (631114881136092003249 : Int) * (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 : Int) = (100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249 : Int) * 15140009528132709454169740130996733377268944707116307417858002195459917945113499000219256001 * 62378013081892160814001 := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogP4 * (q11EdgeS002G019082P07LogY ^ 2)) = N3.frac (100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249) (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249 : Int) * 944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 = (100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249 : Int) * 944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 := rfl
  have hBridge19 : (q11EdgeS002G019082P07LogP4 * (q11EdgeS002G019082P07LogY ^ 2)) = q11EdgeS002G019082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 4 q11EdgeS002G019082P07LogP4 q11EdgeS002G019082P07LogP5 q11EdgeS002G019082P07LogP4_exact hBridge19
theorem q11EdgeS002G019082P07LogP6_exact : (q11EdgeS002G019082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P07LogP6 := by
  have hBridge1 : q11EdgeS002G019082P07LogP6 = N3.frac (63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001) (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001) := rfl
  have hBridge2 : q11EdgeS002G019082P07LogP5 = N3.frac (100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249) (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001) := rfl
  have hBridge3 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hInt4 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge8 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge10 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge9.trans hBridge8
  have hInt11 : (944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100124901741805237487839769565198841958562413062014326842995791579930754984715216788923460230531916891249 : Int) * (631114881136092003249 : Int) * (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 : Int) = (63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001 : Int) * 944403712405834111060774193861870591934444223016902965439762939312223030074009646165838299206834660192326764070001 * 62378013081892160814001 := rfl
  have hBridge15 : (q11EdgeS002G019082P07LogP5 * (q11EdgeS002G019082P07LogY ^ 2)) = N3.frac (63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001) (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001 : Int) * 58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 = (63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001 : Int) * 58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 := rfl
  have hBridge19 : (q11EdgeS002G019082P07LogP5 * (q11EdgeS002G019082P07LogY ^ 2)) = q11EdgeS002G019082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07LogY ^ 2) 5 q11EdgeS002G019082P07LogP5 q11EdgeS002G019082P07LogP6 q11EdgeS002G019082P07LogP5_exact hBridge19
def q11EdgeS002G019082P07LogPositive : QI := ⟨((33761339717 : Rat) / 68719476736), ((540181435475 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P07LogPositive_exact : logPos q11EdgeS002G019082P07LogArgument q11EdgeS002G019082P07LogK = q11EdgeS002G019082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P07LogArgument q11EdgeS002G019082P07LogK q11EdgeS002G019082P07LogDown q11EdgeS002G019082P07LogUp q11EdgeS002G019082P07LogY q11EdgeS002G019082P07LogH0 q11EdgeS002G019082P07LogP6 q11EdgeS002G019082P07LogPositive
    q11EdgeS002G019082P07LogDown_exact q11EdgeS002G019082P07LogUp_exact q11EdgeS002G019082P07LogY_exact q11EdgeS002G019082P07LogH0_exact q11EdgeS002G019082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P07LogDown = N3.frac (112316953529) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G019082P07LogUp = N3.frac (898535628233) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P07LogY = N3.frac (-25121999943) (249755907001) := rfl
  have hBridge7 : q11EdgeS002G019082P07LogH0 = N3.frac (364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092) (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385) := rfl
  have hBridge8 : q11EdgeS002G019082P07LogP6 = N3.frac (63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001) (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (112316953529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112316953528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (249755907001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249755907000 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25121999943 : Int) * 1 < (0 : Int) * 249755907001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25121999942 rfl
  have hBridge16 : q11EdgeS002G019082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082P07LogY) = N3.frac (25121999943) (249755907001) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25121999943) (249755907001))
  have hInt18 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25121999943 : Int) * (364829163376048473262399995449999587545986891587847279031321042246888195645109754002081988603991171008635756481558092 : Int) * (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 : Int) = (-9165238221537827432863249709738089897680306200348646523317552318541025842923820088269047739590792847651450726837464267775188756 : Int) * 249755907001 * 363595429276246132758398064636820177894761025861507641694308731635205866578493713773847745194631344174045804166950385 := rfl
  have hBridge22 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0) = N3.frac (-9165238221537827432863249709738089897680306200348646523317552318541025842923820088269047739590792847651450726837464267775188756) (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9165238221537827432863249709738089897680306200348646523317552318541025842923820088269047739590792847651450726837464267775188756 : Int) * (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 : Int) = (-18330476443075654865726499419476179795360612400697293046635104637082051685847640176538095479181585695302901453674928535550377512 : Int) * 1 * 90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) = N3.frac (-18330476443075654865726499419476179795360612400697293046635104637082051685847640176538095479181585695302901453674928535550377512) (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14713127256567050320167506799837586400714448529242938627448306749264151540231023851558824948658268673601682489231542067634960574610728572771448791001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25121999943 : Int) * (63190315461542303635466299255528195401674376367861730947617328493670331601007964013205517950078294192428374498931056887668001 : Int) * (14713127256567050320167506799837586400714448529242938627448306749264151540231023851558824948658268673601682489231542067634960574610728572771448791001 : Int) = (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943 : Int) * 249755907001 * 58910027127038642145270534713288346233193035882870011925545515675585626988015295368252530072451964643740059868084729654729951371904884001 := rfl
  have hBridge32 : ((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) = N3.frac (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943) (14713127256567050320167506799837586400714448529242938627448306749264151540231023851558824948658268673601682489231542067634960574610728572771448791001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (249755907001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25121999943 : Int) * (-25121999943 : Int) * (62378013081892160814001 : Int) = (631114881136092003249 : Int) * 249755907001 * 249755907001 := rfl
  have hBridge37 : (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) = N3.frac (631114881136092003249) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082P07LogY ^ 2) = (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogY) := pow_two q11EdgeS002G019082P07LogY
  have hBridge39 : (q11EdgeS002G019082P07LogY ^ 2) = N3.frac (631114881136092003249) (62378013081892160814001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 62378013081892160814001 - (631114881136092003249 : Int) * 1) * (62378013081892160814001 : Int) = (61746898200756068810752 : Int) * 1 * 62378013081892160814001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2)) = N3.frac (61746898200756068810752) (62378013081892160814001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14713127256567050320167506799837586400714448529242938627448306749264151540231023851558824948658268673601682489231542067634960574610728572771448791001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62378013081892160814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14564265933467868979083203885192681738751084750510272187302239285915023228387245466654793637915182506243567783704623897473267511164454848656941514752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61746898200756068810752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943 : Int) * 62378013081892160814001 * (14564265933467868979083203885192681738751084750510272187302239285915023228387245466654793637915182506243567783704623897473267511164454848656941514752 : Int) = (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943 : Int) * 14713127256567050320167506799837586400714448529242938627448306749264151540231023851558824948658268673601682489231542067634960574610728572771448791001 * (61746898200756068810752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))) = N3.frac (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943) (14564265933467868979083203885192681738751084750510272187302239285915023228387245466654793637915182506243567783704623897473267511164454848656941514752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14564265933467868979083203885192681738751084750510272187302239285915023228387245466654793637915182506243567783704623897473267511164454848656941514752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943 : Int) * (7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 : Int) = (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943 : Int) * 1 * 14564265933467868979083203885192681738751084750510272187302239285915023228387245466654793637915182506243567783704623897473267511164454848656941514752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2)))) = N3.frac (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943) (7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G019082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G019082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G019082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((898535628233 : Int) * 137438953472 - (112316953529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G019082P07LogUp - q11EdgeS002G019082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898535628232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (112316953529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (898535628232 : Int) = (1 : Int) * 1099511627776 * (112316953529 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082P07LogUp - q11EdgeS002G019082P07LogDown) / q11EdgeS002G019082P07LogDown) = N3.frac (1) (898535628232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18330476443075654865726499419476179795360612400697293046635104637082051685847640176538095479181585695302901453674928535550377512 : Int) * 7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 - (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943 : Int) * 90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385) * (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) = (-51447730131962363958421741535437607184902923002091678375033687795205901559339875036144256506075987801371271392315218841359021250669045170170303456597 : Int) * 90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 * 7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) = N3.frac (-51447730131962363958421741535437607184902923002091678375033687795205901559339875036144256506075987801371271392315218841359021250669045170170303456597) (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-51447730131962363958421741535437607184902923002091678375033687795205901559339875036144256506075987801371271392315218841359021250669045170170303456597 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160) * (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 : Int) = (11941711194080030489608832195704445447059130111347816398619515877444509543691273133496152412377833502227978892038808630705669621612351780222425082066416635288898747 : Int) * 254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) + ((q11EdgeS002G019082P07LogK : Rat) * L2.lo)) = N3.frac (11941711194080030489608832195704445447059130111347816398619515877444509543691273133496152412377833502227978892038808630705669621612351780222425082066416635288898747) (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18330476443075654865726499419476179795360612400697293046635104637082051685847640176538095479181585695302901453674928535550377512 : Int) * 7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 + (1587467101423017770622273062675800267315756545217982951897923862403798346341313170682295073189152383547722855193728664692925278524923943 : Int) * 90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385) * (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) = (-51447730131851241261322130291494048070515616983379575416868428988573046888971609151900364584128227146248030725466878241495460244140540400673558780587 : Int) * 90810106220306801871592366633172047190644210740186058464654601649264743070667890043964230194763890640012607023435118633841145385 * 7282132966733934489541601942596340869375542375255136093651119642957511614193622733327396818957591253121783891852311948736633755582227424328470757376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) = N3.frac (-51447730131851241261322130291494048070515616983379575416868428988573046888971609151900364584128227146248030725466878241495460244140540400673558780587) (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898535628232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51447730131851241261322130291494048070515616983379575416868428988573046888971609151900364584128227146248030725466878241495460244140540400673558780587 : Int) * 898535628232 + (1 : Int) * 254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160) * (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) = (-51447730131567585671240309284130527484237278385979440462467824571074257444593791163584465526225572331062338637655551218809384796787647369191554177707 : Int) * 254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 * 898535628232 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) + ((q11EdgeS002G019082P07LogUp - q11EdgeS002G019082P07LogDown) / q11EdgeS002G019082P07LogDown)) = N3.frac (-51447730131567585671240309284130527484237278385979440462467824571074257444593791163584465526225572331062338637655551218809384796787647369191554177707) (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51447730131567585671240309284130527484237278385979440462467824571074257444593791163584465526225572331062338637655551218809384796787647369191554177707 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160) * (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 : Int) = (11941711194117679480949117201764355974078592762038191711710222436364947726333625529513542080494135254888290747671894197837560766374031307427370785604870496511308613 : Int) * 254874653835687707133956067990871930428143983133929763277789187503512906496776795666458888663515693859262436214830918205782181445377959851496476508160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) + ((q11EdgeS002G019082P07LogUp - q11EdgeS002G019082P07LogDown) / q11EdgeS002G019082P07LogDown)) + ((q11EdgeS002G019082P07LogK : Rat) * L2.hi)) = N3.frac (11941711194117679480949117201764355974078592762038191711710222436364947726333625529513542080494135254888290747671894197837560766374031307427370785604870496511308613) (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540181435472 : Int) * 24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 ≤ (11941711194080030489608832195704445447059130111347816398619515877444509543691273133496152412377833502227978892038808630705669621612351780222425082066416635288898747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19157723089231883251865184789079988873500323383436121803141419463446745594545990000620752742017909601835984125346133509137024063511504618389388409901985336416796672 rfl
  have hInt115 : (11941711194080030489608832195704445447059130111347816398619515877444509543691273133496152412377833502227978892038808630705669621612351780222425082066416635288898747 : Int) * 1099511627776 < ((540181435472 : Int)+1) * 24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5149018037371024609268015664761404638094828816683827850273229308174282017832778506998999060761831099769091349853653459645608902089268225114227590098014663583203327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) + ((q11EdgeS002G019082P07LogK : Rat) * L2.lo))) = N3.frac (540181435472) 1099511627776 := root129_rdn_cert (540181435472 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540181435475 : Int)-1) * 24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 < (11941711194117679480949117201764355974078592762038191711710222436364947726333625529513542080494135254888290747671894197837560766374031307427370785604870496511308613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11939744588707362466297031621484610543720269655924632632882761392480762152682346578420596885199654977550860093624315829726070677073884986645084372826262271518834687 rfl
  have hInt119 : (11941711194117679480949117201764355974078592762038191711710222436364947726333625529513542080494135254888290747671894197837560766374031307427370785604870496511308613 : Int) * 1099511627776 ≤ (540181435475 : Int) * 24306741126602907861133200453841393511595152200119949653414648771621027612378768507619751802779740701605075475199786968782632965600772843503616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12366996537895545394836168832356782967874882544195317020531887379140265459696421929199154917580085724054215381575471139056562288526887856858531627173737728481165312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) + ((q11EdgeS002G019082P07LogUp - q11EdgeS002G019082P07LogDown) / q11EdgeS002G019082P07LogDown)) + ((q11EdgeS002G019082P07LogK : Rat) * L2.hi))) = N3.frac (540181435475) 1099511627776 := root129_rup_cert (540181435475 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082P07LogPositive.lo = N3.frac (33761339717) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G019082P07LogPositive.hi = N3.frac (540181435475) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540181435472 : Int) * 68719476736 = (33761339717 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) + ((q11EdgeS002G019082P07LogK : Rat) * L2.lo))) = q11EdgeS002G019082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540181435475 : Int) * 1099511627776 = (540181435475 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082P07LogY * q11EdgeS002G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P07LogY) * q11EdgeS002G019082P07LogP6) / ((1 : Rat) - (q11EdgeS002G019082P07LogY ^ 2))))) + ((q11EdgeS002G019082P07LogUp - q11EdgeS002G019082P07LogDown) / q11EdgeS002G019082P07LogDown)) + ((q11EdgeS002G019082P07LogK : Rat) * L2.hi))) = q11EdgeS002G019082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082P07LogValue : QI := ⟨((33761339717 : Rat) / 68719476736), ((540181435475 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P07LogValue_exact : logI q11EdgeS002G019082P07LogArgument = q11EdgeS002G019082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P07LogArgument q11EdgeS002G019082P07LogK q11EdgeS002G019082P07LogPositive q11EdgeS002G019082P07LogValue q11EdgeS002G019082P07LogK_exact q11EdgeS002G019082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P07LogArgument = N3.frac (40370967510177127295409092353056171505769) (24700382938252188891132860176271812890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24700382938252188891132860176271812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24700382938252188891132860176271812890624 rfl
  have hInt7 : (0 : Int) * 24700382938252188891132860176271812890625 < (40370967510177127295409092353056171505769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40370967510177127295409092353056171505768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P07LogPositive.lo = N3.frac (33761339717) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G019082P07LogPositive.hi = N3.frac (540181435475) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082P07LogValue.lo = N3.frac (33761339717) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G019082P07LogValue.hi = N3.frac (540181435475) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33761339717 : Int) * 68719476736 = (33761339717 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G019082P07LogPositive.lo = q11EdgeS002G019082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (540181435475 : Int) * 1099511627776 = (540181435475 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082P07LogPositive.hi = q11EdgeS002G019082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P07AtanMagnitude : Rat := ((199053784996609994387 : Rat) / 27359791459375000000)
def q11EdgeS002G019082P07AtanReduced : Rat := ((27359791459375000000 : Rat) / 199053784996609994387)
def q11EdgeS002G019082P07AtanRatio : Rat := ((-89614619159109994387 : Rat) / 823574931445814977548)
def q11EdgeS002G019082P07AtanDown : Rat := ((-934685707 : Rat) / 8589934592)
def q11EdgeS002G019082P07AtanUp : Rat := ((-119639770495 : Rat) / 1099511627776)
def q11EdgeS002G019082P07AtanIndex : Nat := 1
theorem q11EdgeS002G019082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P07AtanArgument = q11EdgeS002G019082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P07AtanArgument = N3.frac (199053784996609994387) (27359791459375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27359791459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27359791459374999999 rfl
  have hInt5 : (0 : Int) * 27359791459375000000 ≤ (199053784996609994387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199053784996609994387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P07AtanMagnitude = N3.frac (199053784996609994387) (27359791459375000000) := rfl
  have hInt8 : (27359791459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27359791459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199053784996609994387 : Int) * 27359791459375000000 = (199053784996609994387 : Int) * 27359791459375000000 := rfl
  have hBridge11 : q11EdgeS002G019082P07AtanArgument = q11EdgeS002G019082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P07AtanMagnitude = q11EdgeS002G019082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P07AtanMagnitude = N3.frac (199053784996609994387) (27359791459375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27359791459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27359791459374999999 rfl
  have hInt5 : (1 : Int) * 27359791459375000000 < (199053784996609994387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171693993537234994386 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27359791459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27359791459375000000 * (199053784996609994387 : Int) = (27359791459375000000 : Int) * 1 * (199053784996609994387 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P07AtanMagnitude) = N3.frac (27359791459375000000) (199053784996609994387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P07AtanReduced = N3.frac (27359791459375000000) (199053784996609994387) := rfl
  have hInt14 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27359791459375000000 : Int) * 199053784996609994387 = (27359791459375000000 : Int) * 199053784996609994387 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P07AtanMagnitude) = q11EdgeS002G019082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P07AtanIndex_exact : atIdx q11EdgeS002G019082P07AtanReduced = q11EdgeS002G019082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P07AtanReduced = N3.frac (27359791459375000000) (199053784996609994387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199053784996609994387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199053784996609994386 rfl
  have hInt12 : (1 : Int) * 199053784996609994387 ≤ (27359791459375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19824546678390005613 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G019082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (199053784996609994387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199053784996609994386 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (27359791459375000000 : Int) * 8 < (3 : Int) * 199053784996609994387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378283023314829983160 rfl
  have hBridge25 : q11EdgeS002G019082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G019082P07AtanIndex]
theorem q11EdgeS002G019082P07AtanRatio_exact : (q11EdgeS002G019082P07AtanReduced - (q11EdgeS002G019082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P07AtanReduced * ((q11EdgeS002G019082P07AtanIndex : Rat) / 4)) = q11EdgeS002G019082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P07AtanReduced = N3.frac (27359791459375000000) (199053784996609994387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G019082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G019082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G019082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796215139986439977548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27359791459375000000 : Int) * 4 - (1 : Int) * 199053784996609994387) * (796215139986439977548 : Int) = (-89614619159109994387 : Int) * 199053784996609994387 * 4 := rfl
  have hBridge16 : (q11EdgeS002G019082P07AtanReduced - ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-89614619159109994387) (796215139986439977548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27359791459375000000 : Int) * (1 : Int) * (199053784996609994387 : Int) = (6839947864843750000 : Int) * 199053784996609994387 * 4 := rfl
  have hBridge22 : (q11EdgeS002G019082P07AtanReduced * ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (6839947864843750000) (199053784996609994387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199053784996609994387 + (6839947864843750000 : Int) * 1) * (199053784996609994387 : Int) = (205893732861453744387 : Int) * 1 * 199053784996609994387 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P07AtanReduced * ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (205893732861453744387) (199053784996609994387) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (796215139986439977548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199053784996609994387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (823574931445814977548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205893732861453744387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-89614619159109994387 : Int) * 199053784996609994387 * (823574931445814977548 : Int) = (-89614619159109994387 : Int) * 796215139986439977548 * (205893732861453744387 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P07AtanReduced - ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P07AtanReduced * ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-89614619159109994387) (823574931445814977548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P07AtanRatio = N3.frac (-89614619159109994387) (823574931445814977548) := rfl
  have hInt35 : (823574931445814977548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (823574931445814977548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-89614619159109994387 : Int) * 823574931445814977548 = (-89614619159109994387 : Int) * 823574931445814977548 := rfl
  have hBridge38 : ((q11EdgeS002G019082P07AtanReduced - ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P07AtanReduced * ((q11EdgeS002G019082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P07AtanDown_exact : rdn q11EdgeS002G019082P07AtanRatio = q11EdgeS002G019082P07AtanDown := by
  have hBridge1 : q11EdgeS002G019082P07AtanRatio = N3.frac (-89614619159109994387) (823574931445814977548) := rfl
  have hInt2 : 0 < (823574931445814977548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-119639770496 : Int) * 823574931445814977548 ≤ (-89614619159109994387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276891105641519530496 rfl
  have hInt4 : (-89614619159109994387 : Int) * 1099511627776 < ((-119639770496 : Int)+1) * 823574931445814977548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546683825804295447051 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P07AtanRatio) = N3.frac (-119639770496) 1099511627776 := root129_rdn_cert (-119639770496 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119639770496 : Int) * 8589934592 = (-934685707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P07AtanRatio) = q11EdgeS002G019082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P07AtanUp_exact : rup q11EdgeS002G019082P07AtanRatio = q11EdgeS002G019082P07AtanUp := by
  have hBridge1 : q11EdgeS002G019082P07AtanRatio = N3.frac (-89614619159109994387) (823574931445814977548) := rfl
  have hInt2 : 0 < (823574931445814977548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-119639770495 : Int)-1) * 823574931445814977548 < (-89614619159109994387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276891105641519530495 rfl
  have hInt4 : (-89614619159109994387 : Int) * 1099511627776 ≤ (-119639770495 : Int) * 823574931445814977548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546683825804295447052 rfl
  have hBridge5 : (rup q11EdgeS002G019082P07AtanRatio) = N3.frac (-119639770495) 1099511627776 := root129_rup_cert (-119639770495 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P07AtanUp = N3.frac (-119639770495) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119639770495 : Int) * 1099511627776 = (-119639770495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P07AtanRatio) = q11EdgeS002G019082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P07AtanH0 : Rat := ((7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357 : Rat) / (3465 * 2 ^ 330))
def q11EdgeS002G019082P07AtanH1 : Rat := ((33996220747001114482488657088012860147059420648532710570092728994991681365271597147 : Rat) / (3465 * 2 ^ 264))
def q11EdgeS002G019082P07AtanH2 : Rat := ((276069003834317827421953962290331587648662639221507047348383117 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS002G019082P07AtanH3 : Rat := ((534091697846830657445996763724986487079695 : Rat) / (693 * 2 ^ 132))
def q11EdgeS002G019082P07AtanH4 : Rat := ((803794002905389462463 : Rat) / (99 * 2 ^ 66))
def q11EdgeS002G019082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P07AtanP1 : Rat := ((873637370870089849 : Rat) / (1 * 2 ^ 66))
def q11EdgeS002G019082P07AtanP2 : Rat := ((763242255780802915445170605332842801 : Rat) / (1 * 2 ^ 132))
def q11EdgeS002G019082P07AtanP3 : Rat := ((666796957677297294620589412642741019062365157462827049 : Rat) / (1 * 2 ^ 198))
def q11EdgeS002G019082P07AtanP4 : Rat := ((582538741009368581399545876115586167822085786367539517292913540177525601 : Rat) / (1 * 2 ^ 264))
def q11EdgeS002G019082P07AtanP5 : Rat := ((508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249 : Rat) / (1 * 2 ^ 330))
def q11EdgeS002G019082P07AtanP6 : Rat := ((444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS002G019082P07AtanH6_exact : hsum (-q11EdgeS002G019082P07AtanDown ^ 2) 6 0 = q11EdgeS002G019082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge8 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (-873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P07AtanH5_exact : hsum (-q11EdgeS002G019082P07AtanDown ^ 2) 5 1 = q11EdgeS002G019082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge8 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (-873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-873637370870089849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH6)) = q11EdgeS002G019082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P07AtanDown ^ 2) 5 0 q11EdgeS002G019082P07AtanH6 q11EdgeS002G019082P07AtanH5 q11EdgeS002G019082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e79980460024171 : q11EdgeS002G019082P07AtanH4 = N3.frac (803794002905389462463) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanH4_exact : hsum (-q11EdgeS002G019082P07AtanDown ^ 2) 4 2 = q11EdgeS002G019082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge8 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (-873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P07AtanH4 = N3.frac (803794002905389462463) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_7e79980460024171
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-873637370870089849 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-873637370870089849 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH5) = N3.frac (-873637370870089849) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-873637370870089849 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (803794002905389462463 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH5)) = N3.frac (803794002905389462463) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (803794002905389462463 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (803794002905389462463 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH5)) = q11EdgeS002G019082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P07AtanDown ^ 2) 4 1 q11EdgeS002G019082P07AtanH5 q11EdgeS002G019082P07AtanH4 q11EdgeS002G019082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30ca0bb594071bd2 : q11EdgeS002G019082P07AtanH3 = N3.frac (534091697846830657445996763724986487079695) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanH3_exact : hsum (-q11EdgeS002G019082P07AtanDown ^ 2) 3 3 = q11EdgeS002G019082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge8 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (-873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P07AtanH3 = N3.frac (534091697846830657445996763724986487079695) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_30ca0bb594071bd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P07AtanH4 = N3.frac (803794002905389462463) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_7e79980460024171
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-873637370870089849 : Int) * (803794002905389462463 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-702224479419409811426944920990622838087 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH4) = N3.frac (-702224479419409811426944920990622838087) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-702224479419409811426944920990622838087 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (534091697846830657445996763724986487079695 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH4)) = N3.frac (534091697846830657445996763724986487079695) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (534091697846830657445996763724986487079695 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (534091697846830657445996763724986487079695 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH4)) = q11EdgeS002G019082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P07AtanDown ^ 2) 3 2 q11EdgeS002G019082P07AtanH4 q11EdgeS002G019082P07AtanH3 q11EdgeS002G019082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4fa99370f7e8a561 : q11EdgeS002G019082P07AtanH2 = N3.frac (276069003834317827421953962290331587648662639221507047348383117) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanH2_exact : hsum (-q11EdgeS002G019082P07AtanDown ^ 2) 2 4 = q11EdgeS002G019082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge8 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (-873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P07AtanH2 = N3.frac (276069003834317827421953962290331587648662639221507047348383117) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_4fa99370f7e8a561
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P07AtanH3 = N3.frac (534091697846830657445996763724986487079695) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_30ca0bb594071bd2
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-873637370870089849 : Int) * (534091697846830657445996763724986487079695 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-466602466710447563138194041554966647661805890272362273516055 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH3) = N3.frac (-466602466710447563138194041554966647661805890272362273516055) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-466602466710447563138194041554966647661805890272362273516055 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (276069003834317827421953962290331587648662639221507047348383117 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH3)) = N3.frac (276069003834317827421953962290331587648662639221507047348383117) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (276069003834317827421953962290331587648662639221507047348383117 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (276069003834317827421953962290331587648662639221507047348383117 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH3)) = q11EdgeS002G019082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P07AtanDown ^ 2) 2 3 q11EdgeS002G019082P07AtanH3 q11EdgeS002G019082P07AtanH2 q11EdgeS002G019082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fce5432744ce2c9d : q11EdgeS002G019082P07AtanH1 = N3.frac (33996220747001114482488657088012860147059420648532710570092728994991681365271597147) (((3465 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanH1_exact : hsum (-q11EdgeS002G019082P07AtanDown ^ 2) 1 5 = q11EdgeS002G019082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge8 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (-873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P07AtanH1 = N3.frac (33996220747001114482488657088012860147059420648532710570092728994991681365271597147) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_fce5432744ce2c9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P07AtanH2 = N3.frac (276069003834317827421953962290331587648662639221507047348383117) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_4fa99370f7e8a561
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-873637370870089849 : Int) * (276069003834317827421953962290331587648662639221507047348383117 : Int) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (-241184198688538180352811759355980446995448417403891405094089444468072806664679333 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH2) = N3.frac (-241184198688538180352811759355980446995448417403891405094089444468072806664679333) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) + (-241184198688538180352811759355980446995448417403891405094089444468072806664679333 : Int) * 3) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (33996220747001114482488657088012860147059420648532710570092728994991681365271597147 : Int) * 3 * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH2)) = N3.frac (33996220747001114482488657088012860147059420648532710570092728994991681365271597147) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (33996220747001114482488657088012860147059420648532710570092728994991681365271597147 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) = (33996220747001114482488657088012860147059420648532710570092728994991681365271597147 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH2)) = q11EdgeS002G019082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P07AtanDown ^ 2) 1 4 q11EdgeS002G019082P07AtanH2 q11EdgeS002G019082P07AtanH1 q11EdgeS002G019082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33e40808453554a3 : q11EdgeS002G019082P07AtanH0 = N3.frac (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357) (((3465 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanH0_exact : hsum (-q11EdgeS002G019082P07AtanDown ^ 2) 0 6 = q11EdgeS002G019082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge8 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (-873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P07AtanH0 = N3.frac (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_33e40808453554a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P07AtanH1 = N3.frac (33996220747001114482488657088012860147059420648532710570092728994991681365271597147) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_fce5432744ce2c9d
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-873637370870089849 : Int) * (33996220747001114482488657088012860147059420648532710570092728994991681365271597147 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (-29700368912929255619879168336103682454976694684520860727536320626799962167084121262569861195622060803 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH1) = N3.frac (-29700368912929255619879168336103682454976694684520860727536320626799962167084121262569861195622060803) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) + (-29700368912929255619879168336103682454976694684520860727536320626799962167084121262569861195622060803 : Int) * 1) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357 : Int) * 1 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH1)) = N3.frac (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) = (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P07AtanDown ^ 2)) * q11EdgeS002G019082P07AtanH1)) = q11EdgeS002G019082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P07AtanDown ^ 2) 0 5 q11EdgeS002G019082P07AtanH1 q11EdgeS002G019082P07AtanH0 q11EdgeS002G019082P07AtanH1_exact hBridge33
theorem q11EdgeS002G019082P07AtanP0_exact : (q11EdgeS002G019082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_688cd2dedbedff68 : q11EdgeS002G019082P07AtanP1 = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanP1_exact : (q11EdgeS002G019082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P07AtanP1 = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_688cd2dedbedff68
  have hBridge2 : q11EdgeS002G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge10 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (873637370870089849 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07AtanP0 * (q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (873637370870089849 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (873637370870089849 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P07AtanP0 * (q11EdgeS002G019082P07AtanDown ^ 2)) = q11EdgeS002G019082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07AtanDown ^ 2) 0 q11EdgeS002G019082P07AtanP0 q11EdgeS002G019082P07AtanP1 q11EdgeS002G019082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb378fae31608605 : q11EdgeS002G019082P07AtanP2 = N3.frac (763242255780802915445170605332842801) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanP2_exact : (q11EdgeS002G019082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P07AtanP2 = N3.frac (763242255780802915445170605332842801) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_bb378fae31608605
  have hBridge2 : q11EdgeS002G019082P07AtanP1 = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_688cd2dedbedff68
  have hBridge3 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge10 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (873637370870089849 : Int) * (873637370870089849 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (763242255780802915445170605332842801 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07AtanP1 * (q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (763242255780802915445170605332842801) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (763242255780802915445170605332842801 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (763242255780802915445170605332842801 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P07AtanP1 * (q11EdgeS002G019082P07AtanDown ^ 2)) = q11EdgeS002G019082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07AtanDown ^ 2) 1 q11EdgeS002G019082P07AtanP1 q11EdgeS002G019082P07AtanP2 q11EdgeS002G019082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_203d026d5226c80d : q11EdgeS002G019082P07AtanP3 = N3.frac (666796957677297294620589412642741019062365157462827049) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanP3_exact : (q11EdgeS002G019082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P07AtanP3 = N3.frac (666796957677297294620589412642741019062365157462827049) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_203d026d5226c80d
  have hBridge2 : q11EdgeS002G019082P07AtanP2 = N3.frac (763242255780802915445170605332842801) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_bb378fae31608605
  have hBridge3 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge10 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (763242255780802915445170605332842801 : Int) * (873637370870089849 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (666796957677297294620589412642741019062365157462827049 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07AtanP2 * (q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (666796957677297294620589412642741019062365157462827049) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (666796957677297294620589412642741019062365157462827049 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (666796957677297294620589412642741019062365157462827049 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P07AtanP2 * (q11EdgeS002G019082P07AtanDown ^ 2)) = q11EdgeS002G019082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07AtanDown ^ 2) 2 q11EdgeS002G019082P07AtanP2 q11EdgeS002G019082P07AtanP3 q11EdgeS002G019082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_446cc85a494dd8da : q11EdgeS002G019082P07AtanP4 = N3.frac (582538741009368581399545876115586167822085786367539517292913540177525601) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanP4_exact : (q11EdgeS002G019082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P07AtanP4 = N3.frac (582538741009368581399545876115586167822085786367539517292913540177525601) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_446cc85a494dd8da
  have hBridge2 : q11EdgeS002G019082P07AtanP3 = N3.frac (666796957677297294620589412642741019062365157462827049) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_203d026d5226c80d
  have hBridge3 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge10 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (666796957677297294620589412642741019062365157462827049 : Int) * (873637370870089849 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (582538741009368581399545876115586167822085786367539517292913540177525601 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07AtanP3 * (q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (582538741009368581399545876115586167822085786367539517292913540177525601) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (582538741009368581399545876115586167822085786367539517292913540177525601 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (582538741009368581399545876115586167822085786367539517292913540177525601 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P07AtanP3 * (q11EdgeS002G019082P07AtanDown ^ 2)) = q11EdgeS002G019082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07AtanDown ^ 2) 3 q11EdgeS002G019082P07AtanP3 q11EdgeS002G019082P07AtanP4 q11EdgeS002G019082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_03d82b9398150941 : q11EdgeS002G019082P07AtanP5 = N3.frac (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanP5_exact : (q11EdgeS002G019082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P07AtanP5 = N3.frac (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_03d82b9398150941
  have hBridge2 : q11EdgeS002G019082P07AtanP4 = N3.frac (582538741009368581399545876115586167822085786367539517292913540177525601) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_446cc85a494dd8da
  have hBridge3 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge10 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (582538741009368581399545876115586167822085786367539517292913540177525601 : Int) * (873637370870089849 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07AtanP4 * (q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P07AtanP4 * (q11EdgeS002G019082P07AtanDown ^ 2)) = q11EdgeS002G019082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07AtanDown ^ 2) 4 q11EdgeS002G019082P07AtanP4 q11EdgeS002G019082P07AtanP5 q11EdgeS002G019082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01354dd50b71ad89 : q11EdgeS002G019082P07AtanP6 = N3.frac (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanP6_exact : (q11EdgeS002G019082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P07AtanP6 = N3.frac (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_01354dd50b71ad89
  have hBridge2 : q11EdgeS002G019082P07AtanP5 = N3.frac (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_03d82b9398150941
  have hBridge3 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-934685707 : Int) * (-934685707 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (873637370870089849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P07AtanDown ^ 2) = (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanDown) := pow_two q11EdgeS002G019082P07AtanDown
  have hBridge10 : (q11EdgeS002G019082P07AtanDown ^ 2) = N3.frac (873637370870089849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (508927614125396958016021794979241595682448729623326357984429221981006830108428053367724249 : Int) * (873637370870089849 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P07AtanP5 * (q11EdgeS002G019082P07AtanDown ^ 2)) = N3.frac (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P07AtanP5 * (q11EdgeS002G019082P07AtanDown ^ 2)) = q11EdgeS002G019082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P07AtanDown ^ 2) 5 q11EdgeS002G019082P07AtanP5 q11EdgeS002G019082P07AtanP6 q11EdgeS002G019082P07AtanP5_exact hBridge19
def q11EdgeS002G019082P07AtanSeries : QI := ⟨((-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523 : Rat) / (45045 * 2 ^ 429)), ((-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS002G019082P07AtanShifted : QI := ⟨((813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413 : Rat) / (4295825958251953125 * 2 ^ 429)), ((813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771 : Rat) / (4295825958251953125 * 2 ^ 429))⟩
def q11EdgeS002G019082P07AtanPositive : QI := ⟨((8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149 : Rat) / (4295825958251953125 * 2 ^ 429)), ((8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027 : Rat) / (4295825958251953125 * 2 ^ 429))⟩
def q11EdgeS002G019082P07AtanValue : QI := ⟨((1576922856187 : Rat) / 1099511627776), ((1576922856189 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_15492c0cb4be0e69 : q11EdgeS002G019082P07AtanSeries.lo = N3.frac (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bca1cae1390e69bd : q11EdgeS002G019082P07AtanSeries.hi = N3.frac (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanSeries_exact : atser q11EdgeS002G019082P07AtanRatio = q11EdgeS002G019082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P07AtanRatio q11EdgeS002G019082P07AtanDown q11EdgeS002G019082P07AtanUp q11EdgeS002G019082P07AtanH0 q11EdgeS002G019082P07AtanP6 q11EdgeS002G019082P07AtanSeries
    q11EdgeS002G019082P07AtanDown_exact q11EdgeS002G019082P07AtanUp_exact q11EdgeS002G019082P07AtanH0_exact q11EdgeS002G019082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P07AtanDown = N3.frac (-934685707) (8589934592) := rfl
  have hBridge5 : q11EdgeS002G019082P07AtanUp = N3.frac (-119639770495) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P07AtanH0 = N3.frac (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_33e40808453554a3
  have hBridge7 : q11EdgeS002G019082P07AtanP6 = N3.frac (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_01354dd50b71ad89
  have hInt8 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-934685707 : Int) * 1 < (0 : Int) * 8589934592 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934685706 rfl
  have hBridge11 : q11EdgeS002G019082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-934685707 : Int) * (7549123392460207062330841048626454348493755383360460231487758830583687180058753452706903297189259439357 : Int) * (((3465 * 2 ^ 363 : Nat) : Int) : Int) = (-7056057735311907107421095233440038861625110135581327807313519524409606874560052272482042972113974071881821170399 : Int) * 8589934592 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanH0) = N3.frac (-7056057735311907107421095233440038861625110135581327807313519524409606874560052272482042972113974071881821170399) (((3465 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G019082P07AtanDown) = N3.frac (934685707) (8589934592) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-934685707) (8589934592))
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (934685707 : Int) * (444618182767699399533414605093563575420815141429824797149397104139024963112605613055409074363672263286048401 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (415578260505282330016365100286003271641652422983640781409715816905937173937554698050863460845824584525810292924904507 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G019082P07AtanDown) * q11EdgeS002G019082P07AtanP6) = N3.frac (415578260505282330016365100286003271641652422983640781409715816905937173937554698050863460845824584525810292924904507) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (415578260505282330016365100286003271641652422983640781409715816905937173937554698050863460845824584525810292924904507 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (415578260505282330016365100286003271641652422983640781409715816905937173937554698050863460845824584525810292924904507 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G019082P07AtanDown) * q11EdgeS002G019082P07AtanP6) / (13 : Rat)) = N3.frac (415578260505282330016365100286003271641652422983640781409715816905937173937554698050863460845824584525810292924904507) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-7056057735311907107421095233440038861625110135581327807313519524409606874560052272482042972113974071881821170399 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (415578260505282330016365100286003271641652422983640781409715816905937173937554698050863460845824584525810292924904507 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanH0) - (((-q11EdgeS002G019082P07AtanDown) * q11EdgeS002G019082P07AtanP6) / (13 : Rat))) = N3.frac (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-7056057735311907107421095233440038861625110135581327807313519524409606874560052272482042972113974071881821170399 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (415578260505282330016365100286003271641652422983640781409715816905937173937554698050863460845824584525810292924904507 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (-6768387143054662866586328588493031118248906105117312760293705739100857754101061438367155654806714551574111059074873246050559540252013 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanH0) + (((-q11EdgeS002G019082P07AtanDown) * q11EdgeS002G019082P07AtanP6) / (13 : Rat))) = N3.frac (-6768387143054662866586328588493031118248906105117312760293705739100857754101061438367155654806714551574111059074873246050559540252013) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-119639770495 : Int) * 8589934592 - (-934685707 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge44 : (q11EdgeS002G019082P07AtanUp - q11EdgeS002G019082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6768387143054662866586328588493031118248906105117312760293705739100857754101061438367155654806714551574111059074873246050559540252013 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanH0) + (((-q11EdgeS002G019082P07AtanDown) * q11EdgeS002G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P07AtanUp - q11EdgeS002G019082P07AtanDown)) = N3.frac (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G019082P07AtanSeries.lo = N3.frac (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_15492c0cb4be0e69
  have hBridge53 : q11EdgeS002G019082P07AtanSeries.hi = N3.frac (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_bca1cae1390e69bd
  have hInt54 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanH0) - (((-q11EdgeS002G019082P07AtanDown) * q11EdgeS002G019082P07AtanP6) / (13 : Rat))) = q11EdgeS002G019082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G019082P07AtanDown * q11EdgeS002G019082P07AtanH0) + (((-q11EdgeS002G019082P07AtanDown) * q11EdgeS002G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P07AtanUp - q11EdgeS002G019082P07AtanDown)) = q11EdgeS002G019082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1d1d1367349b06f3 : q11EdgeS002G019082P07AtanShifted.lo = N3.frac (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c8b3dcfd42a4c6d : q11EdgeS002G019082P07AtanShifted.hi = N3.frac (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanShifted_exact : atanS q11EdgeS002G019082P07AtanReduced = q11EdgeS002G019082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P07AtanReduced q11EdgeS002G019082P07AtanRatio q11EdgeS002G019082P07AtanIndex q11EdgeS002G019082P07AtanSeries q11EdgeS002G019082P07AtanShifted
    q11EdgeS002G019082P07AtanIndex_exact q11EdgeS002G019082P07AtanRatio_exact q11EdgeS002G019082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G019082P07AtanSeries.lo = N3.frac (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_15492c0cb4be0e69
  have hBridge9 : q11EdgeS002G019082P07AtanSeries.hi = N3.frac (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_bca1cae1390e69bd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (-6768387143057542823931630195040044528393888107789789411584982369716027084712219582982542908864207035357772623445637111380529128485523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G019082P07AtanSeries.lo) = N3.frac (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (-6768387142997867238774597730377283618686955094434118620919686025655810366056445485176848715542997571623669746273588940200211683396973 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G019082P07AtanSeries.hi) = N3.frac (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G019082P07AtanShifted.lo = N3.frac (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1d1d1367349b06f3
  have hBridge21 : q11EdgeS002G019082P07AtanShifted.hi = N3.frac (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6c8b3dcfd42a4c6d
  have hInt22 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G019082P07AtanSeries.lo) = q11EdgeS002G019082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G019082P07AtanSeries.hi) = q11EdgeS002G019082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G019082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f2a9164c743be012 : q11EdgeS002G019082P07AtanPositive.lo = N3.frac (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a60843b265c72a50 : q11EdgeS002G019082P07AtanPositive.hi = N3.frac (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P07AtanPositive_exact : atanP q11EdgeS002G019082P07AtanMagnitude = q11EdgeS002G019082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P07AtanMagnitude q11EdgeS002G019082P07AtanReduced q11EdgeS002G019082P07AtanShifted q11EdgeS002G019082P07AtanPositive
    q11EdgeS002G019082P07AtanReduced_exact q11EdgeS002G019082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P07AtanMagnitude = N3.frac (199053784996609994387) (27359791459375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27359791459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27359791459374999999 rfl
  have hInt7 : (1 : Int) * 27359791459375000000 < (199053784996609994387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171693993537234994386 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P07AtanShifted.lo = N3.frac (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1d1d1367349b06f3
  have hBridge24 : q11EdgeS002G019082P07AtanShifted.hi = N3.frac (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6c8b3dcfd42a4c6d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) - (813475270666664391655966334338220243454534914131449599189978290123740480805756900966259720742264207567888267099230590643009434768270422984191348771 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P07AtanShifted.hi) = N3.frac (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) - (813475270660973284355977838412847832198064931957492156325885401089419613621658814560078403400334402773201136715261365858567064145034107839362920413 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P07AtanShifted.lo) = N3.frac (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P07AtanPositive.lo = N3.frac (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f2a9164c743be012
  have hBridge46 : q11EdgeS002G019082P07AtanPositive.hi = N3.frac (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a60843b265c72a50
  have hInt47 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P07AtanShifted.hi) = q11EdgeS002G019082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P07AtanShifted.lo) = q11EdgeS002G019082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P07AtanValue_exact : atanI q11EdgeS002G019082P07AtanArgument = q11EdgeS002G019082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P07AtanArgument q11EdgeS002G019082P07AtanMagnitude q11EdgeS002G019082P07AtanPositive q11EdgeS002G019082P07AtanValue
    q11EdgeS002G019082P07AtanMagnitude_exact q11EdgeS002G019082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P07AtanArgument = N3.frac (199053784996609994387) (27359791459375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27359791459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27359791459374999999 rfl
  have hInt7 : (0 : Int) * 27359791459375000000 ≤ (199053784996609994387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199053784996609994387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P07AtanPositive.lo = N3.frac (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f2a9164c743be012
  have hBridge10 : q11EdgeS002G019082P07AtanPositive.hi = N3.frac (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a60843b265c72a50
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1576922856187 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) ≤ (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5601063232052089493985506227044744470895614956822619861629358312124507643590878772400388553116526421138028565354500292775024566116489825951231770624 rfl
  have hInt13 : (8541328776155648554372668326221561896127040381888642658084287440866534396637966655581274383996285938363197941958904216887121811945111548460878557149 : Int) * 1099511627776 < ((1576922856187 : Int)+1) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 354389990779260133972298783022489826918482832002589642906042684502614129657050142138741043734868580053920663778935142188017737883510174048768229375 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P07AtanPositive.lo) = N3.frac (1576922856187) 1099511627776 := root129_rdn_cert (1576922856187 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1576922856189 : Int)-1) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) < (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5903048693219417702903476921375216611166332617206473413046876749148700339341964729754525659429783504463909385536686287985086721138982408456557821951 rfl
  have hInt17 : (8541328776161339661702434088261091055523299389112936272437450818844981311344741746970591310204455387730580720327130416677523928714015040780522197027 : Int) * 1099511627776 ≤ (1576922856189 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52404529611931925054328088692017686647765171618736091488524247478421433905964184784603937421611496728039843596749146977955582861017591543442178048 rfl
  have hBridge18 : (rup q11EdgeS002G019082P07AtanPositive.hi) = N3.frac (1576922856189) 1099511627776 := root129_rup_cert (1576922856189 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P07AtanValue.lo = N3.frac (1576922856187) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G019082P07AtanValue.hi = N3.frac (1576922856189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1576922856187 : Int) * 1099511627776 = (1576922856187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P07AtanPositive.lo) = q11EdgeS002G019082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1576922856189 : Int) * 1099511627776 = (1576922856189 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P07AtanPositive.hi) = q11EdgeS002G019082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P07 : EV := ⟨⟨((-775975646571 : Rat) / 1099511627776), ((-775975646567 : Rat) / 1099511627776)⟩, ⟨((33761339717 : Rat) / 137438953472), ((540181435475 : Rat) / 2199023255552)⟩, ⟨((1576922856187 : Rat) / 1099511627776), ((1576922856189 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G019082P07AtU_exact : edge q11EdgeS002G019082P07U q11EdgeS002G019082Y = q11EdgeS002G019082P07 := by
  refine q11Edge082_exact q11EdgeS002G019082P07U q11EdgeS002G019082Y q11EdgeS002G019082P07LogArgument q11EdgeS002G019082P07AtanArgument q11EdgeS002G019082P07LogValue q11EdgeS002G019082P07AtanValue q11EdgeS002G019082P07
    q11EdgeS002G019082P07LogArgument_exact q11EdgeS002G019082P07AtanArgument_exact q11EdgeS002G019082P07LogValue_exact q11EdgeS002G019082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P07U = N3.frac (199053784996609994387) (157163554739170330625) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (157163554739170330625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157163554739170330624 rfl
  have hInt18 : (0 : Int) * 157163554739170330625 ≤ (199053784996609994387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199053784996609994387 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P07LogValue.lo = N3.frac (33761339717) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G019082P07LogValue.hi = N3.frac (540181435475) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (33761339717 : Int) * (137438953472 : Int) = (33761339717 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.lo) = N3.frac (33761339717) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (540181435475 : Int) * (2199023255552 : Int) = (540181435475 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.hi) = N3.frac (540181435475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P07AtanValue.lo = N3.frac (1576922856187) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G019082P07AtanValue.hi = N3.frac (1576922856189) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((33761339717 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103677613755 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.lo) - (1 : Rat)) = N3.frac (-103677613755) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4320078897458191233330446336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199053784996609994387 : Int) * (-103677613755 : Int) * (4320078897458191233330446336000 : Int) = (-4127484287469868996485620798637 : Int) * 157163554739170330625 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.lo) - (1 : Rat))) = N3.frac (-4127484287469868996485620798637) (4320078897458191233330446336000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (1576922856187 : Int) * (4320078897458191233330446336 : Int) = (1078607012319957849447578125 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.lo) = N3.frac (1078607012319957849447578125) (4320078897458191233330446336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4320078897458191233330446336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4320078897458191233330446336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4127484287469868996485620798637 : Int) * 4320078897458191233330446336 + (1078607012319957849447578125 : Int) * 4320078897458191233330446336000) * (4320078897458191233330446336000 : Int) = (-3048877275149911147038042673637 : Int) * 4320078897458191233330446336000 * 4320078897458191233330446336 := rfl
  have hBridge57 : ((q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.lo)) = N3.frac (-3048877275149911147038042673637) (4320078897458191233330446336000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((540181435475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658841820077 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1658841820077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157163554739170330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345606311796655298666435706880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199053784996609994387 : Int) * (-1658841820077 : Int) * (345606311796655298666435706880000 : Int) = (-330198742996992358363859833907799 : Int) * 157163554739170330625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.hi) - (1 : Rat))) = N3.frac (-330198742996992358363859833907799) (345606311796655298666435706880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (1576922856189 : Int) * (4320078897458191233330446336 : Int) = (1078607012321325839020546875 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.hi) = N3.frac (1078607012321325839020546875) (4320078897458191233330446336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345606311796655298666435706880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345606311796655298666435706880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-330198742996992358363859833907799 : Int) * 4320078897458191233330446336 + (1078607012321325839020546875 : Int) * 345606311796655298666435706880000) * (345606311796655298666435706880000 : Int) = (-243910182011286291242216083907799 : Int) * 345606311796655298666435706880000 * 4320078897458191233330446336 := rfl
  have hBridge77 : ((q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.hi)) = N3.frac (-243910182011286291242216083907799) (345606311796655298666435706880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4320078897458191233330446336000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-775975646571 : Int) * 4320078897458191233330446336000 ≤ (-3048877275149911147038042673637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3518511022191440190048921714688 rfl
  have hInt80 : (-3048877275149911147038042673637 : Int) * 1099511627776 < ((-775975646571 : Int)+1) * 4320078897458191233330446336000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801567875266751043281524621311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.lo))) = N3.frac (-775975646571) 1099511627776 := root129_rdn_cert (-775975646571 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345606311796655298666435706880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-775975646567 : Int)-1) * 345606311796655298666435706880000 < (-243910182011286291242216083907799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21577435227576299217848396414975 rfl
  have hInt84 : (-243910182011286291242216083907799 : Int) * 1099511627776 ≤ (-775975646567 : Int) * 345606311796655298666435706880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324028876569078999448587310465024 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.hi))) = N3.frac (-775975646567) 1099511627776 := root129_rup_cert (-775975646567 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P07.g.lo = N3.frac (-775975646571) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-775975646571 : Int) * 1099511627776 = (-775975646571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.lo))) = q11EdgeS002G019082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P07.g.hi = N3.frac (-775975646567) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-775975646567 : Int) * 1099511627776 = (-775975646567 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P07AtanValue.hi))) = q11EdgeS002G019082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P07.l.lo = N3.frac (33761339717) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33761339717 : Int) * 137438953472 = (33761339717 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.lo) = q11EdgeS002G019082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P07.l.hi = N3.frac (540181435475) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (540181435475 : Int) * 2199023255552 = (540181435475 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P07LogValue.hi) = q11EdgeS002G019082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P07.a.lo = N3.frac (1576922856187) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1576922856187 : Int) * 1099511627776 = (1576922856187 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G019082P07AtanValue.lo = q11EdgeS002G019082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P07.a.hi = N3.frac (1576922856189) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1576922856189 : Int) * 1099511627776 = (1576922856189 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G019082P07AtanValue.hi = q11EdgeS002G019082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P07_exact : edge (q11EdgeS002G019082X - pinnedEdge 7) q11EdgeS002G019082Y = q11EdgeS002G019082P07 := by
  rw [q11EdgeS002G019082P07U_exact]
  exact q11EdgeS002G019082P07AtU_exact

end Li2Lean.P0.Q11Data
end
