/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G039.Coordinates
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
def q11EdgeS002G039082P07U : Rat := ((198535490700917229707 : Rat) / 157569996313584355625)
def q11EdgeS002G039082P07LogArgument : Rat := ((40497933672239572935719581385135403305849 : Rat) / 24828303738262987421322803092746469140625)
def q11EdgeS002G039082P07AtanArgument : Rat := ((198535490700917229707 : Rat) / 32887575228125000000)
theorem q11EdgeS002G039082P07U_exact : q11EdgeS002G039082X - pinnedEdge 7 = q11EdgeS002G039082P07U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (36 : Int) * 1260559970508674845000) * (157569996313584355625 : Int) = (198535490700917229707 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 7) = N3.frac (198535490700917229707) (157569996313584355625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P07U = N3.frac (198535490700917229707) (157569996313584355625) := rfl
  have hInt9 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (198535490700917229707 : Int) * 157569996313584355625 = (198535490700917229707 : Int) * 157569996313584355625 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 7) = q11EdgeS002G039082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P07LogArgument_exact : q11EdgeS002G039082P07U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P07LogArgument := by
  have hBridge1 : q11EdgeS002G039082P07U = N3.frac (198535490700917229707) (157569996313584355625) := rfl
  have hInt2 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (198535490700917229707 : Int) * (198535490700917229707 : Int) * (24828303738262987421322803092746469140625 : Int) = (39416341067853991789928565760135403305849 : Int) * 157569996313584355625 * 157569996313584355625 := rfl
  have hBridge6 : (q11EdgeS002G039082P07U * q11EdgeS002G039082P07U) = N3.frac (39416341067853991789928565760135403305849) (24828303738262987421322803092746469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07U ^ 2) = (q11EdgeS002G039082P07U * q11EdgeS002G039082P07U) := pow_two q11EdgeS002G039082P07U
  have hBridge8 : (q11EdgeS002G039082P07U ^ 2) = N3.frac (39416341067853991789928565760135403305849) (24828303738262987421322803092746469140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt10 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52620120365000000 : Int) * (52620120365000000 : Int) * (63560457569953247798586375917430961 : Int) = (2768877067227087733225000000000000 : Int) * 252111994101734969 * 252111994101734969 := rfl
  have hBridge14 : (q11EdgeS002G039082Y * q11EdgeS002G039082Y) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G039082Y ^ 2) = (q11EdgeS002G039082Y * q11EdgeS002G039082Y) := pow_two q11EdgeS002G039082Y
  have hBridge16 : (q11EdgeS002G039082Y ^ 2) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := hBridge15.trans hBridge14
  have hInt17 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39416341067853991789928565760135403305849 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 24828303738262987421322803092746469140625) * (24828303738262987421322803092746469140625 : Int) = (40497933672239572935719581385135403305849 : Int) * 24828303738262987421322803092746469140625 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P07U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (40497933672239572935719581385135403305849) (24828303738262987421322803092746469140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P07LogArgument = N3.frac (40497933672239572935719581385135403305849) (24828303738262987421322803092746469140625) := rfl
  have hInt23 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40497933672239572935719581385135403305849 : Int) * 24828303738262987421322803092746469140625 = (40497933672239572935719581385135403305849 : Int) * 24828303738262987421322803092746469140625 := rfl
  have hBridge26 : ((q11EdgeS002G039082P07U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P07AtanArgument_exact : q11EdgeS002G039082P07U / q11EdgeS002G039082Y = q11EdgeS002G039082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P07U = N3.frac (198535490700917229707) (157569996313584355625) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32887575228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (198535490700917229707 : Int) * 252111994101734969 * (32887575228125000000 : Int) = (198535490700917229707 : Int) * 157569996313584355625 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P07U / q11EdgeS002G039082Y) = N3.frac (198535490700917229707) (32887575228125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P07AtanArgument = N3.frac (198535490700917229707) (32887575228125000000) := rfl
  have hInt10 : (32887575228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32887575228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198535490700917229707 : Int) * 32887575228125000000 = (198535490700917229707 : Int) * 32887575228125000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P07U / q11EdgeS002G039082Y) = q11EdgeS002G039082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P07LogK : Int := 1
def q11EdgeS002G039082P07LogDown : Rat := ((448358750591 : Rat) / 549755813888)
def q11EdgeS002G039082P07LogUp : Rat := ((896717501183 : Rat) / 1099511627776)
def q11EdgeS002G039082P07LogY : Rat := ((-101397063297 : Rat) / 998114564479)
theorem q11EdgeS002G039082P07LogK_exact : logRed q11EdgeS002G039082P07LogArgument = q11EdgeS002G039082P07LogK := by
  have hBridge1 : q11EdgeS002G039082P07LogArgument = N3.frac (40497933672239572935719581385135403305849) (24828303738262987421322803092746469140625) := rfl
  have hInt2 : (24828303738262987421322803092746469140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4518977129683842728136270294314720637726 : Int) * 40497933672239572935719581385135403305849 + (7370992315607434892815326961281479737279 : Int) * 24828303738262987421322803092746469140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P07LogArgument.num = (40497933672239572935719581385135403305849 : Int) ∧ q11EdgeS002G039082P07LogArgument.den = (24828303738262987421322803092746469140625 : Nat) := N3.canonical hInt2 (-4518977129683842728136270294314720637726) (7370992315607434892815326961281479737279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40497933672239572935719581385135403305849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40497933672239572935719581385135403305849 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40497933672239572935719581385135403305849 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24828303738262987421322803092746469140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24828303738262987421322803092746469140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24828303738262987421322803092746469140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40497933672239572935719581385135403305849 : Int) * 1 * (24828303738262987421322803092746469140625 : Int) = (40497933672239572935719581385135403305849 : Int) * 24828303738262987421322803092746469140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P07LogArgument / pow2z (0 : Int)) = N3.frac (40497933672239572935719581385135403305849) (24828303738262987421322803092746469140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24828303738262987421322803092746469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24828303738262987421322803092746469140624 rfl
  have hInt41 : (4 : Int) * 24828303738262987421322803092746469140625 < (40497933672239572935719581385135403305849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22180586063666769121867531784420333355046 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G039082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40497933672239572935719581385135403305849 : Int) - (Nat.log2 24828303738262987421322803092746469140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G039082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G039082P07LogDown_exact : rdn (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK) = q11EdgeS002G039082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogArgument = N3.frac (40497933672239572935719581385135403305849) (24828303738262987421322803092746469140625) := rfl
  have hInt10 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49656607476525974842645606185492938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40497933672239572935719581385135403305849 : Int) * 1 * (49656607476525974842645606185492938281250 : Int) = (40497933672239572935719581385135403305849 : Int) * 24828303738262987421322803092746469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK) = N3.frac (40497933672239572935719581385135403305849) (49656607476525974842645606185492938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49656607476525974842645606185492938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896717501182 : Int) * 49656607476525974842645606185492938281250 ≤ (40497933672239572935719581385135403305849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2823218782348314000665664510835648224324 rfl
  have hInt18 : (40497933672239572935719581385135403305849 : Int) * 1099511627776 < ((896717501182 : Int)+1) * 49656607476525974842645606185492938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46833388694177660841979941674657290056925 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK)) = N3.frac (896717501182) 1099511627776 := root129_rdn_cert (896717501182 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P07LogDown = N3.frac (448358750591) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896717501182 : Int) * 549755813888 = (448358750591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK)) = q11EdgeS002G039082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P07LogUp_exact : rup (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK) = q11EdgeS002G039082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogArgument = N3.frac (40497933672239572935719581385135403305849) (24828303738262987421322803092746469140625) := rfl
  have hInt10 : (24828303738262987421322803092746469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49656607476525974842645606185492938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40497933672239572935719581385135403305849 : Int) * 1 * (49656607476525974842645606185492938281250 : Int) = (40497933672239572935719581385135403305849 : Int) * 24828303738262987421322803092746469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK) = N3.frac (40497933672239572935719581385135403305849) (49656607476525974842645606185492938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49656607476525974842645606185492938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896717501183 : Int)-1) * 49656607476525974842645606185492938281250 < (40497933672239572935719581385135403305849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2823218782348314000665664510835648224323 rfl
  have hInt18 : (40497933672239572935719581385135403305849 : Int) * 1099511627776 ≤ (896717501183 : Int) * 49656607476525974842645606185492938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46833388694177660841979941674657290056926 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK)) = N3.frac (896717501183) 1099511627776 := root129_rup_cert (896717501183 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P07LogUp = N3.frac (896717501183) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896717501183 : Int) * 1099511627776 = (896717501183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P07LogArgument / pow2z q11EdgeS002G039082P07LogK)) = q11EdgeS002G039082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P07LogY_exact : logCoordinate q11EdgeS002G039082P07LogDown = q11EdgeS002G039082P07LogY := by
  have hBridge1 : q11EdgeS002G039082P07LogDown = N3.frac (448358750591) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((448358750591 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-101397063297 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P07LogDown - (1 : Rat)) = N3.frac (-101397063297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((448358750591 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (998114564479 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P07LogDown + (1 : Rat)) = N3.frac (998114564479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101397063297 : Int) * 549755813888 * (998114564479 : Int) = (-101397063297 : Int) * 549755813888 * (998114564479 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P07LogDown - (1 : Rat)) / (q11EdgeS002G039082P07LogDown + (1 : Rat))) = N3.frac (-101397063297) (998114564479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P07LogDown = ((q11EdgeS002G039082P07LogDown - (1 : Rat)) / (q11EdgeS002G039082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P07LogDown = N3.frac (-101397063297) (998114564479) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt23 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101397063297 : Int) * 998114564479 = (-101397063297 : Int) * 998114564479 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P07LogDown = q11EdgeS002G039082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P07LogH0 : Rat := ((379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892 : Rat) / 377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385)
def q11EdgeS002G039082P07LogH1 : Rat := ((381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969 : Rat) / 1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955)
def q11EdgeS002G039082P07LogH2 : Rat := ((76698789667194135413420136695640183578193816884784894550811292903718224992 : Rat) / 380665121767898974132240908159632223590961877330020378422285491086840211585)
def q11EdgeS002G039082P07LogH3 : Rat := ((11005646509795772857314476690637988522137313762615 : Rat) / 76420926144745438506475392021493347125578265449037)
def q11EdgeS002G039082P07LogH4 : Rat := ((11051091802083444754547732 : Rat) / 98627035698685281005602659)
def q11EdgeS002G039082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P07LogP1 : Rat := ((10281364445255824510209 : Rat) / 996232683825103848541441)
def q11EdgeS002G039082P07LogP2 : Rat := ((105706454856170608071910150418033674745223681 : Rat) / 992479560321369331252927169110303209423094356481)
def q11EdgeS002G039082P07LogP3 : Rat := ((1086806586592272380724076639093911426419986168847987306053973059329 : Rat) / 988740576020516815927898462752291489846654226831221762135806470355429121)
def q11EdgeS002G039082P07LogP4 : Rat := ((11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761 : Rat) / 985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361)
def q11EdgeS002G039082P07LogP5 : Rat := ((114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049 : Rat) / 981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201)
def q11EdgeS002G039082P07LogP6 : Rat := ((1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241 : Rat) / 977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641)
theorem q11EdgeS002G039082P07LogH6_exact : hsum (q11EdgeS002G039082P07LogY ^ 2) 6 0 = q11EdgeS002G039082P07LogH6 := by
  have hBridge1 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt2 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge6 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge8 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P07LogH5_exact : hsum (q11EdgeS002G039082P07LogY ^ 2) 5 1 = q11EdgeS002G039082P07LogH5 := by
  have hBridge1 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt2 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge6 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge8 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281364445255824510209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 996232683825103848541441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH6)) = q11EdgeS002G039082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 5 0 q11EdgeS002G039082P07LogH6 q11EdgeS002G039082P07LogH5 q11EdgeS002G039082P07LogH6_exact hBridge32
theorem q11EdgeS002G039082P07LogH4_exact : hsum (q11EdgeS002G039082P07LogY ^ 2) 4 2 = q11EdgeS002G039082P07LogH4 := by
  have hBridge1 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt2 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge6 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge8 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogH4 = N3.frac (11051091802083444754547732) (98627035698685281005602659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10958559522076142333955851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281364445255824510209 : Int) * (1 : Int) * (10958559522076142333955851 : Int) = (10281364445255824510209 : Int) * 996232683825103848541441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH5) = N3.frac (10281364445255824510209) (10958559522076142333955851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10958559522076142333955851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98627035698685281005602659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10958559522076142333955851 + (10281364445255824510209 : Int) * 9) * (98627035698685281005602659 : Int) = (11051091802083444754547732 : Int) * 9 * 10958559522076142333955851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH5)) = N3.frac (11051091802083444754547732) (98627035698685281005602659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98627035698685281005602659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98627035698685281005602659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11051091802083444754547732 : Int) * 98627035698685281005602659 = (11051091802083444754547732 : Int) * 98627035698685281005602659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH5)) = q11EdgeS002G039082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 4 1 q11EdgeS002G039082P07LogH5 q11EdgeS002G039082P07LogH4 q11EdgeS002G039082P07LogH5_exact hBridge32
theorem q11EdgeS002G039082P07LogH3_exact : hsum (q11EdgeS002G039082P07LogY ^ 2) 3 3 = q11EdgeS002G039082P07LogH3 := by
  have hBridge1 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt2 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge6 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge8 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogH3 = N3.frac (11005646509795772857314476690637988522137313762615) (76420926144745438506475392021493347125578265449037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P07LogH4 = N3.frac (11051091802083444754547732) (98627035698685281005602659) := rfl
  have hInt19 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98627035698685281005602659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10917275163535062643782198860213335303654037921291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281364445255824510209 : Int) * (11051091802083444754547732 : Int) * (10917275163535062643782198860213335303654037921291 : Int) = (12624478037244316218896832917807602640467977332 : Int) * 996232683825103848541441 * 98627035698685281005602659 := rfl
  have hBridge23 : ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH4) = N3.frac (12624478037244316218896832917807602640467977332) (10917275163535062643782198860213335303654037921291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10917275163535062643782198860213335303654037921291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76420926144745438506475392021493347125578265449037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10917275163535062643782198860213335303654037921291 + (12624478037244316218896832917807602640467977332 : Int) * 7) * (76420926144745438506475392021493347125578265449037 : Int) = (11005646509795772857314476690637988522137313762615 : Int) * 7 * 10917275163535062643782198860213335303654037921291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH4)) = N3.frac (11005646509795772857314476690637988522137313762615) (76420926144745438506475392021493347125578265449037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76420926144745438506475392021493347125578265449037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76420926144745438506475392021493347125578265449037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11005646509795772857314476690637988522137313762615 : Int) * 76420926144745438506475392021493347125578265449037 = (11005646509795772857314476690637988522137313762615 : Int) * 76420926144745438506475392021493347125578265449037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH4)) = q11EdgeS002G039082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 3 2 q11EdgeS002G039082P07LogH4 q11EdgeS002G039082P07LogH3 q11EdgeS002G039082P07LogH4_exact hBridge32
theorem q11EdgeS002G039082P07LogH2_exact : hsum (q11EdgeS002G039082P07LogY ^ 2) 2 4 = q11EdgeS002G039082P07LogH2 := by
  have hBridge1 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt2 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge6 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge8 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogH2 = N3.frac (76698789667194135413420136695640183578193816884784894550811292903718224992) (380665121767898974132240908159632223590961877330020378422285491086840211585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P07LogH3 = N3.frac (11005646509795772857314476690637988522137313762615) (76420926144745438506475392021493347125578265449037) := rfl
  have hInt19 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76420926144745438506475392021493347125578265449037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76133024353579794826448181631926444718192375466004075684457098217368042317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281364445255824510209 : Int) * (11005646509795772857314476690637988522137313762615 : Int) * (76133024353579794826448181631926444718192375466004075684457098217368042317 : Int) = (113153062722868117394391012742747772000288283756163773270838937270036535 : Int) * 996232683825103848541441 * 76420926144745438506475392021493347125578265449037 := rfl
  have hBridge23 : ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH3) = N3.frac (113153062722868117394391012742747772000288283756163773270838937270036535) (76133024353579794826448181631926444718192375466004075684457098217368042317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76133024353579794826448181631926444718192375466004075684457098217368042317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380665121767898974132240908159632223590961877330020378422285491086840211585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76133024353579794826448181631926444718192375466004075684457098217368042317 + (113153062722868117394391012742747772000288283756163773270838937270036535 : Int) * 5) * (380665121767898974132240908159632223590961877330020378422285491086840211585 : Int) = (76698789667194135413420136695640183578193816884784894550811292903718224992 : Int) * 5 * 76133024353579794826448181631926444718192375466004075684457098217368042317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH3)) = N3.frac (76698789667194135413420136695640183578193816884784894550811292903718224992) (380665121767898974132240908159632223590961877330020378422285491086840211585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380665121767898974132240908159632223590961877330020378422285491086840211585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380665121767898974132240908159632223590961877330020378422285491086840211585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76698789667194135413420136695640183578193816884784894550811292903718224992 : Int) * 380665121767898974132240908159632223590961877330020378422285491086840211585 = (76698789667194135413420136695640183578193816884784894550811292903718224992 : Int) * 380665121767898974132240908159632223590961877330020378422285491086840211585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH3)) = q11EdgeS002G039082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 2 3 q11EdgeS002G039082P07LogH3 q11EdgeS002G039082P07LogH2 q11EdgeS002G039082P07LogH3_exact hBridge32
theorem q11EdgeS002G039082P07LogH1_exact : hsum (q11EdgeS002G039082P07LogY ^ 2) 1 5 = q11EdgeS002G039082P07LogH1 := by
  have hBridge1 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt2 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge6 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge8 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogH1 = N3.frac (381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969) (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P07LogH2 = N3.frac (76698789667194135413420136695640183578193816884784894550811292903718224992) (380665121767898974132240908159632223590961877330020378422285491086840211585) := rfl
  have hInt19 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380665121767898974132240908159632223590961877330020378422285491086840211585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (379231035897443955248899667365124425039941641107761531819926551755502901343274471874467530080793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281364445255824510209 : Int) * (76698789667194135413420136695640183578193816884784894550811292903718224992 : Int) * (379231035897443955248899667365124425039941641107761531819926551755502901343274471874467530080793985 : Int) = (788568209078444597052286219077050198149814763907658354565207802597552378801938961743525262943328 : Int) * 996232683825103848541441 * 380665121767898974132240908159632223590961877330020378422285491086840211585 := rfl
  have hBridge23 : ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH2) = N3.frac (788568209078444597052286219077050198149814763907658354565207802597552378801938961743525262943328) (379231035897443955248899667365124425039941641107761531819926551755502901343274471874467530080793985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379231035897443955248899667365124425039941641107761531819926551755502901343274471874467530080793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 379231035897443955248899667365124425039941641107761531819926551755502901343274471874467530080793985 + (788568209078444597052286219077050198149814763907658354565207802597552378801938961743525262943328 : Int) * 3) * (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 : Int) = (381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969 : Int) * 3 * 379231035897443955248899667365124425039941641107761531819926551755502901343274471874467530080793985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH2)) = N3.frac (381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969) (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969 : Int) * 1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 = (381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969 : Int) * 1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH2)) = q11EdgeS002G039082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 1 4 q11EdgeS002G039082P07LogH2 q11EdgeS002G039082P07LogH1 q11EdgeS002G039082P07LogH2_exact hBridge32
theorem q11EdgeS002G039082P07LogH0_exact : hsum (q11EdgeS002G039082P07LogY ^ 2) 0 6 = q11EdgeS002G039082P07LogH0 := by
  have hBridge1 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt2 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge6 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge8 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P07LogH0 = N3.frac (379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892) (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P07LogH1 = N3.frac (381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969) (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955) := rfl
  have hInt19 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281364445255824510209 : Int) * (381596740524679289040056526022355575634391085399484506883622175163295558479680288759698105869623969 : Int) * (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) = (1307778386818650028868797429410647564342093334257442328093303266537351851968121488887887527057553045476394594960143866507 : Int) * 996232683825103848541441 * 1137693107692331865746699002095373275119824923323284595459779655266508704029823415623402590242381955 := rfl
  have hBridge23 : ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH1) = N3.frac (1307778386818650028868797429410647564342093334257442328093303266537351851968121488887887527057553045476394594960143866507) (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 + (1307778386818650028868797429410647564342093334257442328093303266537351851968121488887887527057553045476394594960143866507 : Int) * 1) * (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) = (379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892 : Int) * 1 * 377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH1)) = N3.frac (379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892) (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892 : Int) * 377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 = (379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892 : Int) * 377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P07LogY ^ 2) * q11EdgeS002G039082P07LogH1)) = q11EdgeS002G039082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 0 5 q11EdgeS002G039082P07LogH1 q11EdgeS002G039082P07LogH0 q11EdgeS002G039082P07LogH1_exact hBridge32
theorem q11EdgeS002G039082P07LogP0_exact : (q11EdgeS002G039082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P07LogP0 := by
  have hBridge1 : q11EdgeS002G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P07LogP1_exact : (q11EdgeS002G039082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P07LogP1 := by
  have hBridge1 : q11EdgeS002G039082P07LogP1 = N3.frac (10281364445255824510209) (996232683825103848541441) := rfl
  have hBridge2 : q11EdgeS002G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt4 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge8 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge10 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10281364445255824510209 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 1 * 996232683825103848541441 := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogP0 * (q11EdgeS002G039082P07LogY ^ 2)) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10281364445255824510209 : Int) * 996232683825103848541441 = (10281364445255824510209 : Int) * 996232683825103848541441 := rfl
  have hBridge19 : (q11EdgeS002G039082P07LogP0 * (q11EdgeS002G039082P07LogY ^ 2)) = q11EdgeS002G039082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 0 q11EdgeS002G039082P07LogP0 q11EdgeS002G039082P07LogP1 q11EdgeS002G039082P07LogP0_exact hBridge19
theorem q11EdgeS002G039082P07LogP2_exact : (q11EdgeS002G039082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P07LogP2 := by
  have hBridge1 : q11EdgeS002G039082P07LogP2 = N3.frac (105706454856170608071910150418033674745223681) (992479560321369331252927169110303209423094356481) := rfl
  have hBridge2 : q11EdgeS002G039082P07LogP1 = N3.frac (10281364445255824510209) (996232683825103848541441) := rfl
  have hBridge3 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt4 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge8 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge10 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge9.trans hBridge8
  have hInt11 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992479560321369331252927169110303209423094356481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10281364445255824510209 : Int) * (10281364445255824510209 : Int) * (992479560321369331252927169110303209423094356481 : Int) = (105706454856170608071910150418033674745223681 : Int) * 996232683825103848541441 * 996232683825103848541441 := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogP1 * (q11EdgeS002G039082P07LogY ^ 2)) = N3.frac (105706454856170608071910150418033674745223681) (992479560321369331252927169110303209423094356481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992479560321369331252927169110303209423094356481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992479560321369331252927169110303209423094356481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105706454856170608071910150418033674745223681 : Int) * 992479560321369331252927169110303209423094356481 = (105706454856170608071910150418033674745223681 : Int) * 992479560321369331252927169110303209423094356481 := rfl
  have hBridge19 : (q11EdgeS002G039082P07LogP1 * (q11EdgeS002G039082P07LogY ^ 2)) = q11EdgeS002G039082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 1 q11EdgeS002G039082P07LogP1 q11EdgeS002G039082P07LogP2 q11EdgeS002G039082P07LogP1_exact hBridge19
theorem q11EdgeS002G039082P07LogP3_exact : (q11EdgeS002G039082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P07LogP3 := by
  have hBridge1 : q11EdgeS002G039082P07LogP3 = N3.frac (1086806586592272380724076639093911426419986168847987306053973059329) (988740576020516815927898462752291489846654226831221762135806470355429121) := rfl
  have hBridge2 : q11EdgeS002G039082P07LogP2 = N3.frac (105706454856170608071910150418033674745223681) (992479560321369331252927169110303209423094356481) := rfl
  have hBridge3 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt4 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge8 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge10 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge9.trans hBridge8
  have hInt11 : (992479560321369331252927169110303209423094356481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (988740576020516815927898462752291489846654226831221762135806470355429121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105706454856170608071910150418033674745223681 : Int) * (10281364445255824510209 : Int) * (988740576020516815927898462752291489846654226831221762135806470355429121 : Int) = (1086806586592272380724076639093911426419986168847987306053973059329 : Int) * 992479560321369331252927169110303209423094356481 * 996232683825103848541441 := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogP2 * (q11EdgeS002G039082P07LogY ^ 2)) = N3.frac (1086806586592272380724076639093911426419986168847987306053973059329) (988740576020516815927898462752291489846654226831221762135806470355429121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (988740576020516815927898462752291489846654226831221762135806470355429121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (988740576020516815927898462752291489846654226831221762135806470355429121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1086806586592272380724076639093911426419986168847987306053973059329 : Int) * 988740576020516815927898462752291489846654226831221762135806470355429121 = (1086806586592272380724076639093911426419986168847987306053973059329 : Int) * 988740576020516815927898462752291489846654226831221762135806470355429121 := rfl
  have hBridge19 : (q11EdgeS002G039082P07LogP2 * (q11EdgeS002G039082P07LogY ^ 2)) = q11EdgeS002G039082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 2 q11EdgeS002G039082P07LogP2 q11EdgeS002G039082P07LogP3 q11EdgeS002G039082P07LogP2_exact hBridge19
theorem q11EdgeS002G039082P07LogP4_exact : (q11EdgeS002G039082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P07LogP4 := by
  have hBridge1 : q11EdgeS002G039082P07LogP4 = N3.frac (11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761) (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361) := rfl
  have hBridge2 : q11EdgeS002G039082P07LogP3 = N3.frac (1086806586592272380724076639093911426419986168847987306053973059329) (988740576020516815927898462752291489846654226831221762135806470355429121) := rfl
  have hBridge3 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt4 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge8 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge10 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge9.trans hBridge8
  have hInt11 : (988740576020516815927898462752291489846654226831221762135806470355429121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1086806586592272380724076639093911426419986168847987306053973059329 : Int) * (10281364445255824510209 : Int) * (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 : Int) = (11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761 : Int) * 988740576020516815927898462752291489846654226831221762135806470355429121 * 996232683825103848541441 := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogP3 * (q11EdgeS002G039082P07LogY ^ 2)) = N3.frac (11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761) (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761 : Int) * 985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 = (11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761 : Int) * 985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 := rfl
  have hBridge19 : (q11EdgeS002G039082P07LogP3 * (q11EdgeS002G039082P07LogY ^ 2)) = q11EdgeS002G039082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 3 q11EdgeS002G039082P07LogP3 q11EdgeS002G039082P07LogP4 q11EdgeS002G039082P07LogP3_exact hBridge19
theorem q11EdgeS002G039082P07LogP5_exact : (q11EdgeS002G039082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P07LogP5 := by
  have hBridge1 : q11EdgeS002G039082P07LogP5 = N3.frac (114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049) (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201) := rfl
  have hBridge2 : q11EdgeS002G039082P07LogP4 = N3.frac (11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761) (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361) := rfl
  have hBridge3 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt4 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge8 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge10 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge9.trans hBridge8
  have hInt11 : (985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11173854598259634729638908140818293234543658186003384802248742589519763195826322723189761 : Int) * (10281364445255824510209 : Int) * (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 : Int) = (114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049 : Int) * 985015677655698585062077058091232272831017249630549433298510524040267276216297329544071506703361 * 996232683825103848541441 := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogP4 * (q11EdgeS002G039082P07LogY ^ 2)) = N3.frac (114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049) (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049 : Int) * 981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 = (114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049 : Int) * 981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 := rfl
  have hBridge19 : (q11EdgeS002G039082P07LogP4 * (q11EdgeS002G039082P07LogY ^ 2)) = q11EdgeS002G039082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 4 q11EdgeS002G039082P07LogP4 q11EdgeS002G039082P07LogP5 q11EdgeS002G039082P07LogP4_exact hBridge19
theorem q11EdgeS002G039082P07LogP6_exact : (q11EdgeS002G039082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P07LogP6 := by
  have hBridge1 : q11EdgeS002G039082P07LogP6 = N3.frac (1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241) (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641) := rfl
  have hBridge2 : q11EdgeS002G039082P07LogP5 = N3.frac (114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049) (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201) := rfl
  have hBridge3 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hInt4 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge8 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge10 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge9.trans hBridge8
  have hInt11 : (981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114882471383004913267743011366155373077775595741002866870555007442097161841138338597396719297137232693988770049 : Int) * (10281364445255824510209 : Int) * (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 : Int) = (1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241 : Int) * 981304812160739978143069144323429383036823668003356100157546405694406150390763850138857685087707542321335576294102483201 * 996232683825103848541441 := rfl
  have hBridge15 : (q11EdgeS002G039082P07LogP5 * (q11EdgeS002G039082P07LogY ^ 2)) = N3.frac (1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241) (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241 : Int) * 977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 = (1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241 : Int) * 977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 := rfl
  have hBridge19 : (q11EdgeS002G039082P07LogP5 * (q11EdgeS002G039082P07LogY ^ 2)) = q11EdgeS002G039082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07LogY ^ 2) 5 q11EdgeS002G039082P07LogP5 q11EdgeS002G039082P07LogP6 q11EdgeS002G039082P07LogP5_exact hBridge19
def q11EdgeS002G039082P07LogPositive : QI := ⟨((537954392965 : Rat) / 1099511627776), ((537954392967 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P07LogPositive_exact : logPos q11EdgeS002G039082P07LogArgument q11EdgeS002G039082P07LogK = q11EdgeS002G039082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P07LogArgument q11EdgeS002G039082P07LogK q11EdgeS002G039082P07LogDown q11EdgeS002G039082P07LogUp q11EdgeS002G039082P07LogY q11EdgeS002G039082P07LogH0 q11EdgeS002G039082P07LogP6 q11EdgeS002G039082P07LogPositive
    q11EdgeS002G039082P07LogDown_exact q11EdgeS002G039082P07LogUp_exact q11EdgeS002G039082P07LogY_exact q11EdgeS002G039082P07LogH0_exact q11EdgeS002G039082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P07LogDown = N3.frac (448358750591) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082P07LogUp = N3.frac (896717501183) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082P07LogY = N3.frac (-101397063297) (998114564479) := rfl
  have hBridge7 : q11EdgeS002G039082P07LogH0 = N3.frac (379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892) (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385) := rfl
  have hBridge8 : q11EdgeS002G039082P07LogP6 = N3.frac (1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241) (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (448358750591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448358750590 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (998114564479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998114564478 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101397063297 : Int) * 1 < (0 : Int) * 998114564479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101397063296 rfl
  have hBridge16 : q11EdgeS002G039082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082P07LogY) = N3.frac (101397063297) (998114564479) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101397063297) (998114564479))
  have hInt18 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101397063297 : Int) * (379110131068703541613950417993930960033519205515549540888748669458883719752412203792348096285824956839190591468189599898892 : Int) * (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 : Int) = (-38440653956507299264757804071550225316366724123325328315235738472246963270698149396367983363351243752485701453346889022945056924166924 : Int) * 998114564479 * 377802352681884891585081620564520312469177112181292098560655366192346367900444082303460208758767403793714196873229456032385 := rfl
  have hBridge22 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0) = N3.frac (-38440653956507299264757804071550225316366724123325328315235738472246963270698149396367983363351243752485701453346889022945056924166924) (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38440653956507299264757804071550225316366724123325328315235738472246963270698149396367983363351243752485701453346889022945056924166924 : Int) * (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 : Int) = (-76881307913014598529515608143100450632733448246650656630471476944493926541396298792735966726702487504971402906693778045890113848333848 : Int) * 1 * 377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) = N3.frac (-76881307913014598529515608143100450632733448246650656630471476944493926541396298792735966726702487504971402906693778045890113848333848) (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (975764709958829774124946782177973251297710455971109413733202982087040652366989999050811076998484598631806308141608345674682738123830768323167589990948359039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101397063297 : Int) * (1181148556660346444504438453240581610669181648017255910729647915767512723371757309137444019479923150262321296900866846481331753930241 : Int) * (975764709958829774124946782177973251297710455971109413733202982087040652366989999050811076998484598631806308141608345674682738123830768323167589990948359039 : Int) = (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577 : Int) * 998114564479 * 977607926669383392796893540798249734040899971644455763412253617223614793097917879051115031052688355279393143854355209837862452642755600054832641 := rfl
  have hBridge32 : ((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) = N3.frac (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577) (975764709958829774124946782177973251297710455971109413733202982087040652366989999050811076998484598631806308141608345674682738123830768323167589990948359039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (998114564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101397063297 : Int) * (-101397063297 : Int) * (996232683825103848541441 : Int) = (10281364445255824510209 : Int) * 998114564479 * 998114564479 := rfl
  have hBridge37 : (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) = N3.frac (10281364445255824510209) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082P07LogY ^ 2) = (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogY) := pow_two q11EdgeS002G039082P07LogY
  have hBridge39 : (q11EdgeS002G039082P07LogY ^ 2) = N3.frac (10281364445255824510209) (996232683825103848541441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 996232683825103848541441 - (10281364445255824510209 : Int) * 1) * (996232683825103848541441 : Int) = (985951319379848024031232 : Int) * 1 * 996232683825103848541441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2)) = N3.frac (985951319379848024031232) (996232683825103848541441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (975764709958829774124946782177973251297710455971109413733202982087040652366989999050811076998484598631806308141608345674682738123830768323167589990948359039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (996232683825103848541441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (965694579999444400901150713435554551599354300148249689608596607496834426016805911681517337003358713338678621168838309645784597451526348455544634778717257728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (985951319379848024031232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577 : Int) * 996232683825103848541441 * (965694579999444400901150713435554551599354300148249689608596607496834426016805911681517337003358713338678621168838309645784597451526348455544634778717257728 : Int) = (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577 : Int) * 975764709958829774124946782177973251297710455971109413733202982087040652366989999050811076998484598631806308141608345674682738123830768323167589990948359039 * (985951319379848024031232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))) = N3.frac (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577) (965694579999444400901150713435554551599354300148249689608596607496834426016805911681517337003358713338678621168838309645784597451526348455544634778717257728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (965694579999444400901150713435554551599354300148249689608596607496834426016805911681517337003358713338678621168838309645784597451526348455544634778717257728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577 : Int) * (482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 : Int) = (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577 : Int) * 1 * 965694579999444400901150713435554551599354300148249689608596607496834426016805911681517337003358713338678621168838309645784597451526348455544634778717257728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2)))) = N3.frac (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577) (482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G039082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G039082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((896717501183 : Int) * 549755813888 - (448358750591 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G039082P07LogUp - q11EdgeS002G039082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896717501182 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448358750591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (896717501182 : Int) = (1 : Int) * 1099511627776 * (448358750591 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082P07LogUp - q11EdgeS002G039082P07LogDown) / q11EdgeS002G039082P07LogDown) = N3.frac (1) (896717501182) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76881307913014598529515608143100450632733448246650656630471476944493926541396298792735966726702487504971402906693778045890113848333848 : Int) * 482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 - (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577 : Int) * 377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415) * (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) = (-37900613486288656314124042207207951407015047647954312903698858581933652411394921876148525198951472643405655639740627057262640753959594270518816405365551232513 : Int) * 377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 * 482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) = N3.frac (-37900613486288656314124042207207951407015047647954312903698858581933652411394921876148525198951472643405655639740627057262640753959594270518816405365551232513) (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37900613486288656314124042207207951407015047647954312903698858581933652411394921876148525198951472643405655639740627057262640753959594270518816405365551232513 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640) * (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 : Int) = (8673936655986181792048992411477161508447277481721116561025163471523896423990798549692664166052627833155983213296025737200076849085127570040507872797358793197298430408102863 : Int) * 185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) + ((q11EdgeS002G039082P07LogK : Rat) * L2.lo)) = N3.frac (8673936655986181792048992411477161508447277481721116561025163471523896423990798549692664166052627833155983213296025737200076849085127570040507872797358793197298430408102863) (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76881307913014598529515608143100450632733448246650656630471476944493926541396298792735966726702487504971402906693778045890113848333848 : Int) * 482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 + (119764994962849339363365443640676028346117222091196472128501491169602611947978927136731807715999868687844234696008325566836377582120675199464577 : Int) * 377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415) * (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) = (-37900613486196437268002648215898160015411727106127802642688637298394706263194327864948581425056189151464335740850986996546714343273130259780583485461963508223 : Int) * 377090030706221096197253873683423721799721706436345288646352473591888055540069250839011017379963548410424577969922682081998033594652415 * 482847289999722200450575356717777275799677150074124844804298303748417213008402955840758668501679356669339310584419154822892298725763174227772317389358628864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) = N3.frac (-37900613486196437268002648215898160015411727106127802642688637298394706263194327864948581425056189151464335740850986996546714343273130259780583485461963508223) (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896717501182 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37900613486196437268002648215898160015411727106127802642688637298394706263194327864948581425056189151464335740850986996546714343273130259780583485461963508223 : Int) * 896717501182 + (1 : Int) * 185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640) * (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) = (-37900613485989129831262698725733363170294335753495430547834824086170736473272297420220564906665306222743614966950841544021220584400709556468539780769173768703 : Int) * 185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 * 896717501182 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) + ((q11EdgeS002G039082P07LogUp - q11EdgeS002G039082P07LogDown) / q11EdgeS002G039082P07LogDown)) = N3.frac (-37900613485989129831262698725733363170294335753495430547834824086170736473272297420220564906665306222743614966950841544021220584400709556468539780769173768703) (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37900613485989129831262698725733363170294335753495430547834824086170736473272297420220564906665306222743614966950841544021220584400709556468539780769173768703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640) * (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 : Int) = (8673936656014746863445556865376972421904593251564716510580265838785921685237697134332318413269272268910829095727335634199351656455684028385643576800291941189212449248406577 : Int) * 185896206649893047173471512336344251182875702778538065249654846943140627008235137998692087373146552317695634575001374606813535009418822077692342194903072112640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) + ((q11EdgeS002G039082P07LogUp - q11EdgeS002G039082P07LogDown) / q11EdgeS002G039082P07LogDown)) + ((q11EdgeS002G039082P07LogK : Rat) * L2.hi)) = N3.frac (8673936656014746863445556865376972421904593251564716510580265838785921685237697134332318413269272268910829095727335634199351656455684028385643576800291941189212449248406577) (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537954392965 : Int) * 17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 ≤ (8673936655986181792048992411477161508447277481721116561025163471523896423990798549692664166052627833155983213296025737200076849085127570040507872797358793197298430408102863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124451798828739122552625166577171581697594794684100656615793612642317678236367341519263937186620458235469232543452555728765576222714170330238013302792743663034877175922688 rfl
  have hInt115 : (8673936655986181792048992411477161508447277481721116561025163471523896423990798549692664166052627833155983213296025737200076849085127570040507872797358793197298430408102863 : Int) * 1099511627776 < ((537954392965 : Int)+1) * 17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17603991981106434596230897662129975175702508085654383654455110827583343314217697790497117076030023096232269355312971261601931961144040559674295963719671256336965122824077311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) + ((q11EdgeS002G039082P07LogK : Rat) * L2.lo))) = N3.frac (537954392965) 1099511627776 := root129_rdn_cert (537954392965 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537954392967 : Int)-1) * 17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 < (8673936656014746863445556865376972421904593251564716510580265838785921685237697134332318413269272268910829095727335634199351656455684028385643576800291941189212449248406577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13803636167667805725250711011932750820668645385427707180125256476425770914519053964507523801393628375828396002258570081947441968825656560206448663377617284599303251534282751 rfl
  have hInt119 : (8673936656014746863445556865376972421904593251564716510580265838785921685237697134332318413269272268910829095727335634199351656455684028385643576800291941189212449248406577 : Int) * 1099511627776 ≤ (537954392967 : Int) * 17728443779935173718783522828707146757400102880338484311070904440225660992454065132016381013216643554467738587856423817330697537366754730004533977022464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3924807612267367993532811816774395936731457494910777130945647963799890077935011167508857211823015178639342585597853735383255568541098169798085313644846715400696748465717248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) + ((q11EdgeS002G039082P07LogUp - q11EdgeS002G039082P07LogDown) / q11EdgeS002G039082P07LogDown)) + ((q11EdgeS002G039082P07LogK : Rat) * L2.hi))) = N3.frac (537954392967) 1099511627776 := root129_rup_cert (537954392967 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082P07LogPositive.lo = N3.frac (537954392965) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G039082P07LogPositive.hi = N3.frac (537954392967) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537954392965 : Int) * 1099511627776 = (537954392965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) + ((q11EdgeS002G039082P07LogK : Rat) * L2.lo))) = q11EdgeS002G039082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537954392967 : Int) * 1099511627776 = (537954392967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082P07LogY * q11EdgeS002G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P07LogY) * q11EdgeS002G039082P07LogP6) / ((1 : Rat) - (q11EdgeS002G039082P07LogY ^ 2))))) + ((q11EdgeS002G039082P07LogUp - q11EdgeS002G039082P07LogDown) / q11EdgeS002G039082P07LogDown)) + ((q11EdgeS002G039082P07LogK : Rat) * L2.hi))) = q11EdgeS002G039082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082P07LogValue : QI := ⟨((537954392965 : Rat) / 1099511627776), ((537954392967 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P07LogValue_exact : logI q11EdgeS002G039082P07LogArgument = q11EdgeS002G039082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P07LogArgument q11EdgeS002G039082P07LogK q11EdgeS002G039082P07LogPositive q11EdgeS002G039082P07LogValue q11EdgeS002G039082P07LogK_exact q11EdgeS002G039082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P07LogArgument = N3.frac (40497933672239572935719581385135403305849) (24828303738262987421322803092746469140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24828303738262987421322803092746469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24828303738262987421322803092746469140624 rfl
  have hInt7 : (0 : Int) * 24828303738262987421322803092746469140625 < (40497933672239572935719581385135403305849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40497933672239572935719581385135403305848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P07LogPositive.lo = N3.frac (537954392965) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082P07LogPositive.hi = N3.frac (537954392967) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082P07LogValue.lo = N3.frac (537954392965) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082P07LogValue.hi = N3.frac (537954392967) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (537954392965 : Int) * 1099511627776 = (537954392965 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082P07LogPositive.lo = q11EdgeS002G039082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (537954392967 : Int) * 1099511627776 = (537954392967 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082P07LogPositive.hi = q11EdgeS002G039082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P07AtanMagnitude : Rat := ((198535490700917229707 : Rat) / 32887575228125000000)
def q11EdgeS002G039082P07AtanReduced : Rat := ((32887575228125000000 : Rat) / 198535490700917229707)
def q11EdgeS002G039082P07AtanRatio : Rat := ((-66985189788417229707 : Rat) / 827029538031793918828)
def q11EdgeS002G039082P07AtanDown : Rat := ((-89054854361 : Rat) / 1099511627776)
def q11EdgeS002G039082P07AtanUp : Rat := ((-11131856795 : Rat) / 137438953472)
def q11EdgeS002G039082P07AtanIndex : Nat := 1
theorem q11EdgeS002G039082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P07AtanArgument = q11EdgeS002G039082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P07AtanArgument = N3.frac (198535490700917229707) (32887575228125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32887575228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32887575228124999999 rfl
  have hInt5 : (0 : Int) * 32887575228125000000 ≤ (198535490700917229707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198535490700917229707 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P07AtanMagnitude = N3.frac (198535490700917229707) (32887575228125000000) := rfl
  have hInt8 : (32887575228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32887575228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198535490700917229707 : Int) * 32887575228125000000 = (198535490700917229707 : Int) * 32887575228125000000 := rfl
  have hBridge11 : q11EdgeS002G039082P07AtanArgument = q11EdgeS002G039082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P07AtanMagnitude = q11EdgeS002G039082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P07AtanMagnitude = N3.frac (198535490700917229707) (32887575228125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32887575228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32887575228124999999 rfl
  have hInt5 : (1 : Int) * 32887575228125000000 < (198535490700917229707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165647915472792229706 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32887575228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32887575228125000000 * (198535490700917229707 : Int) = (32887575228125000000 : Int) * 1 * (198535490700917229707 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P07AtanMagnitude) = N3.frac (32887575228125000000) (198535490700917229707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P07AtanReduced = N3.frac (32887575228125000000) (198535490700917229707) := rfl
  have hInt14 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32887575228125000000 : Int) * 198535490700917229707 = (32887575228125000000 : Int) * 198535490700917229707 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P07AtanMagnitude) = q11EdgeS002G039082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P07AtanIndex_exact : atIdx q11EdgeS002G039082P07AtanReduced = q11EdgeS002G039082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P07AtanReduced = N3.frac (32887575228125000000) (198535490700917229707) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (198535490700917229707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198535490700917229706 rfl
  have hInt12 : (1 : Int) * 198535490700917229707 ≤ (32887575228125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64565111124082770293 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G039082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (198535490700917229707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198535490700917229706 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (32887575228125000000 : Int) * 8 < (3 : Int) * 198535490700917229707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332505870277751689120 rfl
  have hBridge25 : q11EdgeS002G039082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G039082P07AtanIndex]
theorem q11EdgeS002G039082P07AtanRatio_exact : (q11EdgeS002G039082P07AtanReduced - (q11EdgeS002G039082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P07AtanReduced * ((q11EdgeS002G039082P07AtanIndex : Rat) / 4)) = q11EdgeS002G039082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P07AtanReduced = N3.frac (32887575228125000000) (198535490700917229707) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G039082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G039082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794141962803668918828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32887575228125000000 : Int) * 4 - (1 : Int) * 198535490700917229707) * (794141962803668918828 : Int) = (-66985189788417229707 : Int) * 198535490700917229707 * 4 := rfl
  have hBridge16 : (q11EdgeS002G039082P07AtanReduced - ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-66985189788417229707) (794141962803668918828) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32887575228125000000 : Int) * (1 : Int) * (198535490700917229707 : Int) = (8221893807031250000 : Int) * 198535490700917229707 * 4 := rfl
  have hBridge22 : (q11EdgeS002G039082P07AtanReduced * ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (8221893807031250000) (198535490700917229707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 198535490700917229707 + (8221893807031250000 : Int) * 1) * (198535490700917229707 : Int) = (206757384507948479707 : Int) * 1 * 198535490700917229707 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P07AtanReduced * ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (206757384507948479707) (198535490700917229707) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (794141962803668918828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198535490700917229707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (827029538031793918828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206757384507948479707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-66985189788417229707 : Int) * 198535490700917229707 * (827029538031793918828 : Int) = (-66985189788417229707 : Int) * 794141962803668918828 * (206757384507948479707 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P07AtanReduced - ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P07AtanReduced * ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-66985189788417229707) (827029538031793918828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P07AtanRatio = N3.frac (-66985189788417229707) (827029538031793918828) := rfl
  have hInt35 : (827029538031793918828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (827029538031793918828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-66985189788417229707 : Int) * 827029538031793918828 = (-66985189788417229707 : Int) * 827029538031793918828 := rfl
  have hBridge38 : ((q11EdgeS002G039082P07AtanReduced - ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P07AtanReduced * ((q11EdgeS002G039082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P07AtanDown_exact : rdn q11EdgeS002G039082P07AtanRatio = q11EdgeS002G039082P07AtanDown := by
  have hBridge1 : q11EdgeS002G039082P07AtanRatio = N3.frac (-66985189788417229707) (827029538031793918828) := rfl
  have hInt2 : 0 < (827029538031793918828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-89054854361 : Int) * 827029538031793918828 ≤ (-66985189788417229707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519596763004922267276 rfl
  have hInt4 : (-66985189788417229707 : Int) * 1099511627776 < ((-89054854361 : Int)+1) * 827029538031793918828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307432775026871651551 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P07AtanRatio) = N3.frac (-89054854361) 1099511627776 := root129_rdn_cert (-89054854361 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89054854361 : Int) * 1099511627776 = (-89054854361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P07AtanRatio) = q11EdgeS002G039082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P07AtanUp_exact : rup q11EdgeS002G039082P07AtanRatio = q11EdgeS002G039082P07AtanUp := by
  have hBridge1 : q11EdgeS002G039082P07AtanRatio = N3.frac (-66985189788417229707) (827029538031793918828) := rfl
  have hInt2 : 0 < (827029538031793918828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-89054854360 : Int)-1) * 827029538031793918828 < (-66985189788417229707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519596763004922267275 rfl
  have hInt4 : (-66985189788417229707 : Int) * 1099511627776 ≤ (-89054854360 : Int) * 827029538031793918828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307432775026871651552 rfl
  have hBridge5 : (rup q11EdgeS002G039082P07AtanRatio) = N3.frac (-89054854360) 1099511627776 := root129_rup_cert (-89054854360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P07AtanUp = N3.frac (-11131856795) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89054854360 : Int) * 137438953472 = (-11131856795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P07AtanRatio) = q11EdgeS002G039082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P07AtanH0 : Rat := ((811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G039082P07AtanH1 : Rat := ((223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G039082P07AtanH2 : Rat := ((110792424814043646767985669439495923240176988655921255248728756215495100063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G039082P07AtanH3 : Rat := ((13086761000941028845453191280545988926840181962365 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G039082P07AtanH4 : Rat := ((1202437010181235512300277 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G039082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P07AtanP1 : Rat := ((7930767085258920718321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P07AtanP2 : Rat := ((62897066560626277046036526466945862625059041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P07AtanP3 : Rat := ((498821985238354388636958618360173319202575289558364758590755390161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P07AtanP4 : Rat := ((3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P07AtanP5 : Rat := ((31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P07AtanP6 : Rat := ((248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P07AtanH6_exact : hsum (-q11EdgeS002G039082P07AtanDown ^ 2) 6 0 = q11EdgeS002G039082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge8 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (-7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P07AtanH5_exact : hsum (-q11EdgeS002G039082P07AtanDown ^ 2) 5 1 = q11EdgeS002G039082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge8 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (-7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7930767085258920718321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH6)) = q11EdgeS002G039082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P07AtanDown ^ 2) 5 0 q11EdgeS002G039082P07AtanH6 q11EdgeS002G039082P07AtanH5 q11EdgeS002G039082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45b949668509228f : q11EdgeS002G039082P07AtanH4 = N3.frac (1202437010181235512300277) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanH4_exact : hsum (-q11EdgeS002G039082P07AtanDown ^ 2) 4 2 = q11EdgeS002G039082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge8 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (-7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P07AtanH4 = N3.frac (1202437010181235512300277) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45b949668509228f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7930767085258920718321 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-720978825932629156211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH5) = N3.frac (-720978825932629156211) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-720978825932629156211 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202437010181235512300277 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH5)) = N3.frac (1202437010181235512300277) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202437010181235512300277 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202437010181235512300277 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH5)) = q11EdgeS002G039082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P07AtanDown ^ 2) 4 1 q11EdgeS002G039082P07AtanH5 q11EdgeS002G039082P07AtanH4 q11EdgeS002G039082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1951e1b3c75e3d61 : q11EdgeS002G039082P07AtanH3 = N3.frac (13086761000941028845453191280545988926840181962365) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanH3_exact : hsum (-q11EdgeS002G039082P07AtanDown ^ 2) 3 3 = q11EdgeS002G039082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge8 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (-7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P07AtanH3 = N3.frac (13086761000941028845453191280545988926840181962365) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1951e1b3c75e3d61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P07AtanH4 = N3.frac (1202437010181235512300277) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45b949668509228f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-7930767085258920718321 : Int) * (1202437010181235512300277 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-9536247862442488339996030557222607151887274917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH4) = N3.frac (-9536247862442488339996030557222607151887274917) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-9536247862442488339996030557222607151887274917 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13086761000941028845453191280545988926840181962365 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH4)) = N3.frac (13086761000941028845453191280545988926840181962365) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13086761000941028845453191280545988926840181962365 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13086761000941028845453191280545988926840181962365 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH4)) = q11EdgeS002G039082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P07AtanDown ^ 2) 3 2 q11EdgeS002G039082P07AtanH4 q11EdgeS002G039082P07AtanH3 q11EdgeS002G039082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ecc62fce26be007b : q11EdgeS002G039082P07AtanH2 = N3.frac (110792424814043646767985669439495923240176988655921255248728756215495100063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanH2_exact : hsum (-q11EdgeS002G039082P07AtanDown ^ 2) 2 4 = q11EdgeS002G039082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge8 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (-7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P07AtanH2 = N3.frac (110792424814043646767985669439495923240176988655921255248728756215495100063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ecc62fce26be007b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P07AtanH3 = N3.frac (13086761000941028845453191280545988926840181962365) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1951e1b3c75e3d61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-7930767085258920718321 : Int) * (13086761000941028845453191280545988926840181962365 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-103788053398913199152414621461588651390899369448547822586486893187989165 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH3) = N3.frac (-103788053398913199152414621461588651390899369448547822586486893187989165) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-103788053398913199152414621461588651390899369448547822586486893187989165 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110792424814043646767985669439495923240176988655921255248728756215495100063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH3)) = N3.frac (110792424814043646767985669439495923240176988655921255248728756215495100063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110792424814043646767985669439495923240176988655921255248728756215495100063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110792424814043646767985669439495923240176988655921255248728756215495100063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH3)) = q11EdgeS002G039082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P07AtanDown ^ 2) 2 3 q11EdgeS002G039082P07AtanH3 q11EdgeS002G039082P07AtanH2 q11EdgeS002G039082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c28b9a2e5ba50f39 : q11EdgeS002G039082P07AtanH1 = N3.frac (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanH1_exact : hsum (-q11EdgeS002G039082P07AtanDown ^ 2) 1 5 = q11EdgeS002G039082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge8 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (-7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P07AtanH1 = N3.frac (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c28b9a2e5ba50f39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P07AtanH2 = N3.frac (110792424814043646767985669439495923240176988655921255248728756215495100063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ecc62fce26be007b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7930767085258920718321 : Int) * (110792424814043646767985669439495923240176988655921255248728756215495100063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-878668916011241053758284944812257906582390553100296385188467307605850547639826711133967732354223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH2) = N3.frac (-878668916011241053758284944812257906582390553100296385188467307605850547639826711133967732354223) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-878668916011241053758284944812257906582390553100296385188467307605850547639826711133967732354223 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH2)) = N3.frac (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH2)) = q11EdgeS002G039082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P07AtanDown ^ 2) 1 4 q11EdgeS002G039082P07AtanH2 q11EdgeS002G039082P07AtanH1 q11EdgeS002G039082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6601df074e00fc38 : q11EdgeS002G039082P07AtanH0 = N3.frac (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanH0_exact : hsum (-q11EdgeS002G039082P07AtanDown ^ 2) 0 6 = q11EdgeS002G039082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge8 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (-7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P07AtanH0 = N3.frac (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6601df074e00fc38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P07AtanH1 = N3.frac (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c28b9a2e5ba50f39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7930767085258920718321 : Int) * (223399969855684317597718994202990714126701584294348244459250901513727220659327431041277051395986257 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1771733127779296266822599600521800667246833434927148345096862052837559068907027066554931245251088155276572442478684114497 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH1) = N3.frac (-1771733127779296266822599600521800667246833434927148345096862052837559068907027066554931245251088155276572442478684114497) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1771733127779296266822599600521800667246833434927148345096862052837559068907027066554931245251088155276572442478684114497 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH1)) = N3.frac (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P07AtanDown ^ 2)) * q11EdgeS002G039082P07AtanH1)) = q11EdgeS002G039082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P07AtanDown ^ 2) 0 5 q11EdgeS002G039082P07AtanH1 q11EdgeS002G039082P07AtanH0 q11EdgeS002G039082P07AtanH1_exact hBridge33
theorem q11EdgeS002G039082P07AtanP0_exact : (q11EdgeS002G039082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1271565199db844 : q11EdgeS002G039082P07AtanP1 = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanP1_exact : (q11EdgeS002G039082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P07AtanP1 = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1271565199db844
  have hBridge2 : q11EdgeS002G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge10 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7930767085258920718321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07AtanP0 * (q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7930767085258920718321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7930767085258920718321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P07AtanP0 * (q11EdgeS002G039082P07AtanDown ^ 2)) = q11EdgeS002G039082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07AtanDown ^ 2) 0 q11EdgeS002G039082P07AtanP0 q11EdgeS002G039082P07AtanP1 q11EdgeS002G039082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8aee9c815b03923 : q11EdgeS002G039082P07AtanP2 = N3.frac (62897066560626277046036526466945862625059041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanP2_exact : (q11EdgeS002G039082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P07AtanP2 = N3.frac (62897066560626277046036526466945862625059041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8aee9c815b03923
  have hBridge2 : q11EdgeS002G039082P07AtanP1 = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1271565199db844
  have hBridge3 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge10 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7930767085258920718321 : Int) * (7930767085258920718321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62897066560626277046036526466945862625059041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07AtanP1 * (q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (62897066560626277046036526466945862625059041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62897066560626277046036526466945862625059041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62897066560626277046036526466945862625059041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P07AtanP1 * (q11EdgeS002G039082P07AtanDown ^ 2)) = q11EdgeS002G039082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07AtanDown ^ 2) 1 q11EdgeS002G039082P07AtanP1 q11EdgeS002G039082P07AtanP2 q11EdgeS002G039082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c4b4f3e9ad68c17 : q11EdgeS002G039082P07AtanP3 = N3.frac (498821985238354388636958618360173319202575289558364758590755390161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanP3_exact : (q11EdgeS002G039082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P07AtanP3 = N3.frac (498821985238354388636958618360173319202575289558364758590755390161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c4b4f3e9ad68c17
  have hBridge2 : q11EdgeS002G039082P07AtanP2 = N3.frac (62897066560626277046036526466945862625059041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8aee9c815b03923
  have hBridge3 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge10 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62897066560626277046036526466945862625059041 : Int) * (7930767085258920718321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (498821985238354388636958618360173319202575289558364758590755390161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07AtanP2 * (q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (498821985238354388636958618360173319202575289558364758590755390161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498821985238354388636958618360173319202575289558364758590755390161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (498821985238354388636958618360173319202575289558364758590755390161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P07AtanP2 * (q11EdgeS002G039082P07AtanDown ^ 2)) = q11EdgeS002G039082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07AtanDown ^ 2) 2 q11EdgeS002G039082P07AtanP2 q11EdgeS002G039082P07AtanP3 q11EdgeS002G039082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e629a769cc6b811 : q11EdgeS002G039082P07AtanP4 = N3.frac (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanP4_exact : (q11EdgeS002G039082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P07AtanP4 = N3.frac (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e629a769cc6b811
  have hBridge2 : q11EdgeS002G039082P07AtanP3 = N3.frac (498821985238354388636958618360173319202575289558364758590755390161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c4b4f3e9ad68c17
  have hBridge3 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge10 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (498821985238354388636958618360173319202575289558364758590755390161 : Int) * (7930767085258920718321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07AtanP3 * (q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P07AtanP3 * (q11EdgeS002G039082P07AtanDown ^ 2)) = q11EdgeS002G039082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07AtanDown ^ 2) 3 q11EdgeS002G039082P07AtanP3 q11EdgeS002G039082P07AtanP4 q11EdgeS002G039082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2cf1872fc0fec28 : q11EdgeS002G039082P07AtanP5 = N3.frac (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanP5_exact : (q11EdgeS002G039082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P07AtanP5 = N3.frac (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2cf1872fc0fec28
  have hBridge2 : q11EdgeS002G039082P07AtanP4 = N3.frac (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e629a769cc6b811
  have hBridge3 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge10 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3956040981931852211699511401703783360381550328569813030741070207723641791975488735839681 : Int) * (7930767085258920718321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07AtanP4 * (q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P07AtanP4 * (q11EdgeS002G039082P07AtanDown ^ 2)) = q11EdgeS002G039082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07AtanDown ^ 2) 4 q11EdgeS002G039082P07AtanP4 q11EdgeS002G039082P07AtanP5 q11EdgeS002G039082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2c3161742764cfa : q11EdgeS002G039082P07AtanP6 = N3.frac (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanP6_exact : (q11EdgeS002G039082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P07AtanP6 = N3.frac (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2c3161742764cfa
  have hBridge2 : q11EdgeS002G039082P07AtanP5 = N3.frac (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2cf1872fc0fec28
  have hBridge3 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89054854361 : Int) * (-89054854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7930767085258920718321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P07AtanDown ^ 2) = (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanDown) := pow_two q11EdgeS002G039082P07AtanDown
  have hBridge10 : (q11EdgeS002G039082P07AtanDown ^ 2) = N3.frac (7930767085258920718321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31374439607440514206380046292137828046818565558025766532514282319604915053269721208017991108808539421615495601 : Int) * (7930767085258920718321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P07AtanP5 * (q11EdgeS002G039082P07AtanDown ^ 2)) = N3.frac (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P07AtanP5 * (q11EdgeS002G039082P07AtanDown ^ 2)) = q11EdgeS002G039082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P07AtanDown ^ 2) 5 q11EdgeS002G039082P07AtanP5 q11EdgeS002G039082P07AtanP6 q11EdgeS002G039082P07AtanP5_exact hBridge19
def q11EdgeS002G039082P07AtanSeries : QI := ⟨((-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339 : Rat) / (4095 * 2 ^ 520)), ((-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G039082P07AtanShifted : QI := ⟨((220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309 : Rat) / (390529632568359375 * 2 ^ 520)), ((220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS002G039082P07AtanPositive : QI := ⟨((1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557 : Rat) / (390529632568359375 * 2 ^ 520)), ((1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS002G039082P07AtanValue : QI := ⟨((773306408141 : Rat) / 549755813888), ((386653204071 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_16788c36a488acea : q11EdgeS002G039082P07AtanSeries.lo = N3.frac (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7282761fffdad18f : q11EdgeS002G039082P07AtanSeries.hi = N3.frac (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanSeries_exact : atser q11EdgeS002G039082P07AtanRatio = q11EdgeS002G039082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P07AtanRatio q11EdgeS002G039082P07AtanDown q11EdgeS002G039082P07AtanUp q11EdgeS002G039082P07AtanH0 q11EdgeS002G039082P07AtanP6 q11EdgeS002G039082P07AtanSeries
    q11EdgeS002G039082P07AtanDown_exact q11EdgeS002G039082P07AtanUp_exact q11EdgeS002G039082P07AtanH0_exact q11EdgeS002G039082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P07AtanDown = N3.frac (-89054854361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P07AtanUp = N3.frac (-11131856795) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G039082P07AtanH0 = N3.frac (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6601df074e00fc38
  have hBridge7 : q11EdgeS002G039082P07AtanP6 = N3.frac (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2c3161742764cfa
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-89054854361 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89054854360 rfl
  have hBridge11 : q11EdgeS002G039082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-89054854361 : Int) * (811636978469596909474791939580426939746610491306278258196560835257466441866397949241783355037992328747032926728936776298943 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-72280212911612045439653297180111632565335319546675266928635479694930187918256942389396087058822362458402250900717048737679205463240423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanH0) = N3.frac (-72280212911612045439653297180111632565335319546675266928635479694930187918256942389396087058822362458402250900717048737679205463240423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G039082P07AtanDown) = N3.frac (89054854361) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-89054854361) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (89054854361 : Int) * (248823372957133043603511099329056507784180077747124450211001714189945349889076421290190304168500844134457208335876623080275335605921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22158929240310269094211343578996132116259419643567824900082953377106930224920888202796977255700133878099647790138127839678411224165692344271481 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G039082P07AtanDown) * q11EdgeS002G039082P07AtanP6) = N3.frac (22158929240310269094211343578996132116259419643567824900082953377106930224920888202796977255700133878099647790138127839678411224165692344271481) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22158929240310269094211343578996132116259419643567824900082953377106930224920888202796977255700133878099647790138127839678411224165692344271481 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22158929240310269094211343578996132116259419643567824900082953377106930224920888202796977255700133878099647790138127839678411224165692344271481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G039082P07AtanDown) * q11EdgeS002G039082P07AtanP6) / (13 : Rat)) = N3.frac (22158929240310269094211343578996132116259419643567824900082953377106930224920888202796977255700133878099647790138127839678411224165692344271481) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-72280212911612045439653297180111632565335319546675266928635479694930187918256942389396087058822362458402250900717048737679205463240423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22158929240310269094211343578996132116259419643567824900082953377106930224920888202796977255700133878099647790138127839678411224165692344271481 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanH0) - (((-q11EdgeS002G039082P07AtanDown) * q11EdgeS002G039082P07AtanP6) / (13 : Rat))) = N3.frac (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-72280212911612045439653297180111632565335319546675266928635479694930187918256942389396087058822362458402250900717048737679205463240423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22158929240310269094211343578996132116259419643567824900082953377106930224920888202796977255700133878099647790138127839678411224165692344271481 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1135958403269169445224324683760190889266503488353586543084432688961630029067023464673784246189984285844582024208570625442499718471143716722775357745339876865309 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanH0) + (((-q11EdgeS002G039082P07AtanDown) * q11EdgeS002G039082P07AtanP6) / (13 : Rat))) = N3.frac (-1135958403269169445224324683760190889266503488353586543084432688961630029067023464673784246189984285844582024208570625442499718471143716722775357745339876865309) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11131856795 : Int) * 1099511627776 - (-89054854361 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G039082P07AtanUp - q11EdgeS002G039082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1135958403269169445224324683760190889266503488353586543084432688961630029067023464673784246189984285844582024208570625442499718471143716722775357745339876865309 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanH0) + (((-q11EdgeS002G039082P07AtanDown) * q11EdgeS002G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P07AtanUp - q11EdgeS002G039082P07AtanDown)) = N3.frac (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G039082P07AtanSeries.lo = N3.frac (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16788c36a488acea
  have hBridge53 : q11EdgeS002G039082P07AtanSeries.hi = N3.frac (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7282761fffdad18f
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanH0) - (((-q11EdgeS002G039082P07AtanDown) * q11EdgeS002G039082P07AtanP6) / (13 : Rat))) = q11EdgeS002G039082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G039082P07AtanDown * q11EdgeS002G039082P07AtanH0) + (((-q11EdgeS002G039082P07AtanDown) * q11EdgeS002G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P07AtanUp - q11EdgeS002G039082P07AtanDown)) = q11EdgeS002G039082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c6774149888eb48c : q11EdgeS002G039082P07AtanShifted.lo = N3.frac (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e85afe1b0079f23 : q11EdgeS002G039082P07AtanShifted.hi = N3.frac (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanShifted_exact : atanS q11EdgeS002G039082P07AtanReduced = q11EdgeS002G039082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P07AtanReduced q11EdgeS002G039082P07AtanRatio q11EdgeS002G039082P07AtanIndex q11EdgeS002G039082P07AtanSeries q11EdgeS002G039082P07AtanShifted
    q11EdgeS002G039082P07AtanIndex_exact q11EdgeS002G039082P07AtanRatio_exact q11EdgeS002G039082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G039082P07AtanSeries.lo = N3.frac (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16788c36a488acea
  have hBridge9 : q11EdgeS002G039082P07AtanSeries.hi = N3.frac (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7282761fffdad18f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1135958403269183405349746079229720242412958255916819786518808136691317081327651042039825946349552047940253115292913828220607505491682714121846582131516767898339 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G039082P07AtanSeries.lo) = N3.frac (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1135958403256385884910780695572683248610500472331546033690219632098861781317357567403317305975591632352537024586671134159557558350386857262368672217010618594589 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G039082P07AtanSeries.hi) = N3.frac (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G039082P07AtanShifted.lo = N3.frac (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6774149888eb48c
  have hBridge21 : q11EdgeS002G039082P07AtanShifted.hi = N3.frac (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e85afe1b0079f23
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G039082P07AtanSeries.lo) = q11EdgeS002G039082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G039082P07AtanSeries.hi) = q11EdgeS002G039082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G039082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_12c1d343590a4018 : q11EdgeS002G039082P07AtanPositive.lo = N3.frac (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f70beb056c310fed : q11EdgeS002G039082P07AtanPositive.hi = N3.frac (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P07AtanPositive_exact : atanP q11EdgeS002G039082P07AtanMagnitude = q11EdgeS002G039082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P07AtanMagnitude q11EdgeS002G039082P07AtanReduced q11EdgeS002G039082P07AtanShifted q11EdgeS002G039082P07AtanPositive
    q11EdgeS002G039082P07AtanReduced_exact q11EdgeS002G039082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P07AtanMagnitude = N3.frac (198535490700917229707) (32887575228125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32887575228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32887575228124999999 rfl
  have hInt7 : (1 : Int) * 32887575228125000000 < (198535490700917229707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165647915472792229706 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P07AtanShifted.lo = N3.frac (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6774149888eb48c
  have hBridge24 : q11EdgeS002G039082P07AtanShifted.hi = N3.frac (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e85afe1b0079f23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (220049059759262180380476366564981100666513776589247131710249997248788852217822262795194833983027232418647086382159246632082528204266875680614454604563525972710853392934918003 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P07AtanShifted.hi) = N3.frac (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (220049059758041713722162927188600958398780329766364283156277100468150907456377808363482355372990972088336458212646369123567935505555101715433111101053528704018599264874375309 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P07AtanShifted.lo) = N3.frac (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P07AtanPositive.lo = N3.frac (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12c1d343590a4018
  have hBridge46 : q11EdgeS002G039082P07AtanPositive.hi = N3.frac (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f70beb056c310fed
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P07AtanShifted.hi) = q11EdgeS002G039082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P07AtanShifted.lo) = q11EdgeS002G039082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P07AtanValue_exact : atanI q11EdgeS002G039082P07AtanArgument = q11EdgeS002G039082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P07AtanArgument q11EdgeS002G039082P07AtanMagnitude q11EdgeS002G039082P07AtanPositive q11EdgeS002G039082P07AtanValue
    q11EdgeS002G039082P07AtanMagnitude_exact q11EdgeS002G039082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P07AtanArgument = N3.frac (198535490700917229707) (32887575228125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32887575228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32887575228124999999 rfl
  have hInt7 : (0 : Int) * 32887575228125000000 ≤ (198535490700917229707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198535490700917229707 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P07AtanPositive.lo = N3.frac (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12c1d343590a4018
  have hBridge10 : q11EdgeS002G039082P07AtanPositive.hi = N3.frac (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f70beb056c310fed
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1546612816282 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 915402784658110569890158178791773168283650049778590953544752898422139118876406778234601236925310375269734500651482630322184812296713640938987624321971108370268836105899999232 rfl
  have hInt13 : (1885530301918964813253429872331873304508889206495473464461366577903267252708059705623769343080598890443778079617645580132483764110254223901849524666219650767605957491805628557 : Int) * 1099511627776 < ((1546612816282 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 425050669275359525880243002059128684549064868076044077748654916813227670751307451990097865882147377083553596498753218756089654258826427516350407725878363629731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P07AtanPositive.lo) = N3.frac (1546612816282) 1099511627776 := root129_rdn_cert (1546612816282 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1546612816284 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 916866620222406201122337224342595509347629795282947333095141172572774054407326896882349791863975477128802833893396350871844902666105654853429121553851963383028829858494939135 rfl
  have hInt17 : (1885530301920185279918445578977920797255474659222610822279503049273178372625971199131658655638773721925212203301195746402764797294717177112422240502507348378574901780105418611 : Int) * 1099511627776 ≤ (1546612816284 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 423586833711063894648063956508306343485085122571687698198266642662592735220387333342349310943482275224485263256839498206429563889434413601908910493997508616971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS002G039082P07AtanPositive.hi) = N3.frac (1546612816284) 1099511627776 := root129_rup_cert (1546612816284 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P07AtanValue.lo = N3.frac (773306408141) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G039082P07AtanValue.hi = N3.frac (386653204071) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1546612816282 : Int) * 549755813888 = (773306408141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P07AtanPositive.lo) = q11EdgeS002G039082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1546612816284 : Int) * 274877906944 = (386653204071 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P07AtanPositive.hi) = q11EdgeS002G039082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P07 : EV := ⟨⟨((-361827182155 : Rat) / 549755813888), ((-180913591077 : Rat) / 274877906944)⟩, ⟨((537954392965 : Rat) / 2199023255552), ((537954392967 : Rat) / 2199023255552)⟩, ⟨((773306408141 : Rat) / 549755813888), ((386653204071 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G039082P07AtU_exact : edge q11EdgeS002G039082P07U q11EdgeS002G039082Y = q11EdgeS002G039082P07 := by
  refine q11Edge082_exact q11EdgeS002G039082P07U q11EdgeS002G039082Y q11EdgeS002G039082P07LogArgument q11EdgeS002G039082P07AtanArgument q11EdgeS002G039082P07LogValue q11EdgeS002G039082P07AtanValue q11EdgeS002G039082P07
    q11EdgeS002G039082P07LogArgument_exact q11EdgeS002G039082P07AtanArgument_exact q11EdgeS002G039082P07LogValue_exact q11EdgeS002G039082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P07U = N3.frac (198535490700917229707) (157569996313584355625) := rfl
  have hBridge5 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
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
  have hInt17 : 0 < (157569996313584355625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157569996313584355624 rfl
  have hInt18 : (0 : Int) * 157569996313584355625 ≤ (198535490700917229707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198535490700917229707 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P07LogValue.lo = N3.frac (537954392965) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082P07LogValue.hi = N3.frac (537954392967) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (537954392965 : Int) * (2199023255552 : Int) = (537954392965 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.lo) = N3.frac (537954392965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (537954392967 : Int) * (2199023255552 : Int) = (537954392967 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.hi) = N3.frac (537954392967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P07AtanValue.lo = N3.frac (773306408141) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G039082P07AtanValue.hi = N3.frac (386653204071) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((537954392965 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661068862587 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1661068862587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346500086270814908388663623680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (198535490700917229707 : Int) * (-1661068862587 : Int) * (346500086270814908388663623680000 : Int) = (-329781121721724498147037497272009 : Int) * 157569996313584355625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.lo) - (1 : Rat))) = N3.frac (-329781121721724498147037497272009) (346500086270814908388663623680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (773306408141 : Int) * (2165625539192593177429147648 : Int) = (635804316803206810804140625 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.lo) = N3.frac (635804316803206810804140625) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346500086270814908388663623680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346500086270814908388663623680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-329781121721724498147037497272009 : Int) * 2165625539192593177429147648 + (635804316803206810804140625 : Int) * 346500086270814908388663623680000) * (346500086270814908388663623680000 : Int) = (-228052431033211408418374997272009 : Int) * 346500086270814908388663623680000 * 2165625539192593177429147648 := rfl
  have hBridge57 : ((q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.lo)) = N3.frac (-228052431033211408418374997272009) (346500086270814908388663623680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((537954392967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661068862585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1661068862585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157569996313584355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69300017254162981677732724736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (198535490700917229707 : Int) * (-1661068862585 : Int) * (69300017254162981677732724736000 : Int) = (-65956224344265485433127132562519 : Int) * 157569996313584355625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.hi) - (1 : Rat))) = N3.frac (-65956224344265485433127132562519) (69300017254162981677732724736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (386653204071 : Int) * (1082812769596296588714573824 : Int) = (317902158402014500092421875 : Int) * 252111994101734969 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.hi) = N3.frac (317902158402014500092421875) (1082812769596296588714573824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69300017254162981677732724736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69300017254162981677732724736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65956224344265485433127132562519 : Int) * 1082812769596296588714573824 + (317902158402014500092421875 : Int) * 69300017254162981677732724736000) * (69300017254162981677732724736000 : Int) = (-45610486206536557427212132562519 : Int) * 69300017254162981677732724736000 * 1082812769596296588714573824 := rfl
  have hBridge77 : ((q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.hi)) = N3.frac (-45610486206536557427212132562519) (69300017254162981677732724736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346500086270814908388663623680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-723654364310 : Int) * 346500086270814908388663623680000 ≤ (-228052431033211408418374997272009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66467848848218125245287829078016 rfl
  have hInt80 : (-228052431033211408418374997272009 : Int) * 1099511627776 < ((-723654364310 : Int)+1) * 346500086270814908388663623680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280032237422596783143375794601983 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.lo))) = N3.frac (-723654364310) 1099511627776 := root129_rdn_cert (-723654364310 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69300017254162981677732724736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-723654364308 : Int)-1) * 69300017254162981677732724736000 < (-45610486206536557427212132562519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60238601834374707765000070496255 rfl
  have hInt84 : (-45610486206536557427212132562519 : Int) * 1099511627776 ≤ (-723654364308 : Int) * 69300017254162981677732724736000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9061415419788273912732654239744 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.hi))) = N3.frac (-723654364308) 1099511627776 := root129_rup_cert (-723654364308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P07.g.lo = N3.frac (-361827182155) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-723654364310 : Int) * 549755813888 = (-361827182155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.lo))) = q11EdgeS002G039082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P07.g.hi = N3.frac (-180913591077) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-723654364308 : Int) * 274877906944 = (-180913591077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P07AtanValue.hi))) = q11EdgeS002G039082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P07.l.lo = N3.frac (537954392965) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (537954392965 : Int) * 2199023255552 = (537954392965 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.lo) = q11EdgeS002G039082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P07.l.hi = N3.frac (537954392967) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (537954392967 : Int) * 2199023255552 = (537954392967 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P07LogValue.hi) = q11EdgeS002G039082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P07.a.lo = N3.frac (773306408141) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (773306408141 : Int) * 549755813888 = (773306408141 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G039082P07AtanValue.lo = q11EdgeS002G039082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P07.a.hi = N3.frac (386653204071) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (386653204071 : Int) * 274877906944 = (386653204071 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G039082P07AtanValue.hi = q11EdgeS002G039082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P07_exact : edge (q11EdgeS002G039082X - pinnedEdge 7) q11EdgeS002G039082Y = q11EdgeS002G039082P07 := by
  rw [q11EdgeS002G039082P07U_exact]
  exact q11EdgeS002G039082P07AtU_exact

end Li2Lean.P0.Q11Data
end
