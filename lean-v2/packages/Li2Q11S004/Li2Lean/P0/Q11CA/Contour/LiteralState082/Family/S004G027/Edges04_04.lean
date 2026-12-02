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
def q11EdgeS004G027082P04U : Rat := ((7306769761745141978851 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082P04LogArgument : Rat := ((81794821323116616714518113217867984131280201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082P04AtanArgument : Rat := ((7306769761745141978851 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082P04U_exact : q11EdgeS004G027082X - pinnedEdge 4 = q11EdgeS004G027082P04U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (24 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (7306769761745141978851 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 4) = N3.frac (7306769761745141978851) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P04U = N3.frac (7306769761745141978851) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7306769761745141978851 : Int) * 6083348409525503245000 = (7306769761745141978851 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 4) = q11EdgeS004G027082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P04LogArgument_exact : q11EdgeS004G027082P04U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P04LogArgument := by
  have hBridge1 : q11EdgeS004G027082P04U = N3.frac (7306769761745141978851) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7306769761745141978851 : Int) * (7306769761745141978851 : Int) * (37007127871676469940066328070505530025000000 : Int) = (53388884351153158878995613217867984131280201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082P04U * q11EdgeS004G027082P04U) = N3.frac (53388884351153158878995613217867984131280201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04U ^ 2) = (q11EdgeS004G027082P04U * q11EdgeS004G027082P04U) := pow_two q11EdgeS004G027082P04U
  have hBridge8 : (q11EdgeS004G027082P04U ^ 2) = N3.frac (53388884351153158878995613217867984131280201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((53388884351153158878995613217867984131280201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (81794821323116616714518113217867984131280201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P04U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (81794821323116616714518113217867984131280201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P04LogArgument = N3.frac (81794821323116616714518113217867984131280201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81794821323116616714518113217867984131280201 : Int) * 37007127871676469940066328070505530025000000 = (81794821323116616714518113217867984131280201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082P04U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P04AtanArgument_exact : q11EdgeS004G027082P04U / q11EdgeS004G027082Y = q11EdgeS004G027082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P04U = N3.frac (7306769761745141978851) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7306769761745141978851 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (7306769761745141978851 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P04U / q11EdgeS004G027082Y) = N3.frac (7306769761745141978851) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P04AtanArgument = N3.frac (7306769761745141978851) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7306769761745141978851 : Int) * 5329722035150000000000 = (7306769761745141978851 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P04U / q11EdgeS004G027082Y) = q11EdgeS004G027082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P04LogK : Int := 1
def q11EdgeS004G027082P04LogDown : Rat := ((607547534143 : Rat) / 549755813888)
def q11EdgeS004G027082P04LogUp : Rat := ((1215095068287 : Rat) / 1099511627776)
def q11EdgeS004G027082P04LogY : Rat := ((57791720255 : Rat) / 1157303348031)
theorem q11EdgeS004G027082P04LogK_exact : logRed q11EdgeS004G027082P04LogArgument = q11EdgeS004G027082P04LogK := by
  have hBridge1 : q11EdgeS004G027082P04LogArgument = N3.frac (81794821323116616714518113217867984131280201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14731786114542303927767531819748788347759801 : Int) * 81794821323116616714518113217867984131280201 + (-32560857389086834734591284734492666312590343 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P04LogArgument.num = (81794821323116616714518113217867984131280201 : Int) ∧ q11EdgeS004G027082P04LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (14731786114542303927767531819748788347759801) (-32560857389086834734591284734492666312590343) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 81794821323116616714518113217867984131280201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (81794821323116616714518113217867984131280201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 81794821323116616714518113217867984131280201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74014255743352939880132656141011060050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81794821323116616714518113217867984131280201 : Int) * 1 * (74014255743352939880132656141011060050000000 : Int) = (81794821323116616714518113217867984131280201 : Int) * 37007127871676469940066328070505530025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P04LogArgument / pow2z (1 : Int)) = N3.frac (81794821323116616714518113217867984131280201) (74014255743352939880132656141011060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (74014255743352939880132656141011060050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74014255743352939880132656141011060049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (81794821323116616714518113217867984131280201 : Int) * 3 ≤ (4 : Int) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50672559004061909376976284910440287806159397 rfl
  have hBridge42 : (q11EdgeS004G027082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (74014255743352939880132656141011060050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74014255743352939880132656141011060049999999 rfl
  have hInt45 : (2 : Int) * 74014255743352939880132656141011060050000000 ≤ (81794821323116616714518113217867984131280201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97355952482643970383289027371581832293840603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 81794821323116616714518113217867984131280201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G027082P04LogDown_exact : rdn (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK) = q11EdgeS004G027082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogArgument = N3.frac (81794821323116616714518113217867984131280201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74014255743352939880132656141011060050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81794821323116616714518113217867984131280201 : Int) * 1 * (74014255743352939880132656141011060050000000 : Int) = (81794821323116616714518113217867984131280201 : Int) * 37007127871676469940066328070505530025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK) = N3.frac (81794821323116616714518113217867984131280201) (74014255743352939880132656141011060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (74014255743352939880132656141011060050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1215095068286 : Int) * 74014255743352939880132656141011060050000000 ≤ (81794821323116616714518113217867984131280201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20117127005057287213897303923634505970462976 rfl
  have hInt18 : (81794821323116616714518113217867984131280201 : Int) * 1099511627776 < ((1215095068286 : Int)+1) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53897128738295652666235352217376554079537023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK)) = N3.frac (1215095068286) 1099511627776 := root129_rdn_cert (1215095068286 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P04LogDown = N3.frac (607547534143) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1215095068286 : Int) * 549755813888 = (607547534143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK)) = q11EdgeS004G027082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P04LogUp_exact : rup (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK) = q11EdgeS004G027082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogArgument = N3.frac (81794821323116616714518113217867984131280201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74014255743352939880132656141011060050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81794821323116616714518113217867984131280201 : Int) * 1 * (74014255743352939880132656141011060050000000 : Int) = (81794821323116616714518113217867984131280201 : Int) * 37007127871676469940066328070505530025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK) = N3.frac (81794821323116616714518113217867984131280201) (74014255743352939880132656141011060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (74014255743352939880132656141011060050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1215095068287 : Int)-1) * 74014255743352939880132656141011060050000000 < (81794821323116616714518113217867984131280201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20117127005057287213897303923634505970462975 rfl
  have hInt18 : (81794821323116616714518113217867984131280201 : Int) * 1099511627776 ≤ (1215095068287 : Int) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53897128738295652666235352217376554079537024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK)) = N3.frac (1215095068287) 1099511627776 := root129_rup_cert (1215095068287 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P04LogUp = N3.frac (1215095068287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1215095068287 : Int) * 1099511627776 = (1215095068287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P04LogArgument / pow2z q11EdgeS004G027082P04LogK)) = q11EdgeS004G027082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P04LogY_exact : logCoordinate q11EdgeS004G027082P04LogDown = q11EdgeS004G027082P04LogY := by
  have hBridge1 : q11EdgeS004G027082P04LogDown = N3.frac (607547534143) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((607547534143 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (57791720255 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P04LogDown - (1 : Rat)) = N3.frac (57791720255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((607547534143 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1157303348031 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P04LogDown + (1 : Rat)) = N3.frac (1157303348031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57791720255 : Int) * 549755813888 * (1157303348031 : Int) = (57791720255 : Int) * 549755813888 * (1157303348031 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P04LogDown - (1 : Rat)) / (q11EdgeS004G027082P04LogDown + (1 : Rat))) = N3.frac (57791720255) (1157303348031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P04LogDown = ((q11EdgeS004G027082P04LogDown - (1 : Rat)) / (q11EdgeS004G027082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P04LogDown = N3.frac (57791720255) (1157303348031) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt23 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57791720255 : Int) * 1157303348031 = (57791720255 : Int) * 1157303348031 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P04LogDown = q11EdgeS004G027082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P04LogH0 : Rat := ((36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628 : Rat) / 36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853)
def q11EdgeS004G027082P04LogH1 : Rat := ((9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431 : Rat) / 27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773)
def q11EdgeS004G027082P04LogH2 : Rat := ((20592346808804331016598108253770591291302619377870963228081433122319190368 : Rat) / 102778311173744644358543691753200954834942402080315922126937978295624977465)
def q11EdgeS004G027082P04LogH3 : Rat := ((2196758079484463639854166692055431173100129348159 : Rat) / 15347479212405419648550010225256597230692511295013)
def q11EdgeS004G027082P04LogH4 : Rat := ((182258276288539143490516 : Rat) / 1636984603666820114149619)
def q11EdgeS004G027082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P04LogP1 : Rat := ((3339882930032177265025 : Rat) / 1339351039363761911576961)
def q11EdgeS004G027082P04LogP2 : Rat := ((11154817986320321496383202422884489088250625 : Rat) / 1793861206644789309570780415939082793197825995521)
def q11EdgeS004G027082P04LogP3 : Rat := ((37255786180127146812533780320258873350938902329685610974246890625 : Rat) / 2402609871594030647342579807217684658479173035643748828941407284832791681)
def q11EdgeS004G027082P04LogP4 : Rat := ((124429964307935352174418166531186527726962838508275275252352743433261921899422812890625 : Rat) / 3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441)
def q11EdgeS004G027082P04LogP5 : Rat := ((415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625 : Rat) / 4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801)
def q11EdgeS004G027082P04LogP6 : Rat := ((1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625 : Rat) / 5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761)
theorem q11EdgeS004G027082P04LogH6_exact : hsum (q11EdgeS004G027082P04LogY ^ 2) 6 0 = q11EdgeS004G027082P04LogH6 := by
  have hBridge1 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt2 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge6 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge8 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P04LogH5_exact : hsum (q11EdgeS004G027082P04LogY ^ 2) 5 1 = q11EdgeS004G027082P04LogH5 := by
  have hBridge1 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt2 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge6 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge8 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3339882930032177265025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1339351039363761911576961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH6)) = q11EdgeS004G027082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 5 0 q11EdgeS004G027082P04LogH6 q11EdgeS004G027082P04LogH5 q11EdgeS004G027082P04LogH6_exact hBridge32
theorem q11EdgeS004G027082P04LogH4_exact : hsum (q11EdgeS004G027082P04LogY ^ 2) 4 2 = q11EdgeS004G027082P04LogH4 := by
  have hBridge1 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt2 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge6 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge8 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogH4 = N3.frac (182258276288539143490516) (1636984603666820114149619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14732861433001381027346571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3339882930032177265025 : Int) * (1 : Int) * (14732861433001381027346571 : Int) = (3339882930032177265025 : Int) * 1339351039363761911576961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH5) = N3.frac (3339882930032177265025) (14732861433001381027346571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14732861433001381027346571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1636984603666820114149619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14732861433001381027346571 + (3339882930032177265025 : Int) * 9) * (1636984603666820114149619 : Int) = (182258276288539143490516 : Int) * 9 * 14732861433001381027346571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH5)) = N3.frac (182258276288539143490516) (1636984603666820114149619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1636984603666820114149619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1636984603666820114149619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182258276288539143490516 : Int) * 1636984603666820114149619 = (182258276288539143490516 : Int) * 1636984603666820114149619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH5)) = q11EdgeS004G027082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 4 1 q11EdgeS004G027082P04LogH5 q11EdgeS004G027082P04LogH4 q11EdgeS004G027082P04LogH5_exact hBridge32
theorem q11EdgeS004G027082P04LogH3_exact : hsum (q11EdgeS004G027082P04LogY ^ 2) 3 3 = q11EdgeS004G027082P04LogH3 := by
  have hBridge1 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt2 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge6 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge8 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogH3 = N3.frac (2196758079484463639854166692055431173100129348159) (15347479212405419648550010225256597230692511295013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P04LogH4 = N3.frac (182258276288539143490516) (1636984603666820114149619) := rfl
  have hInt19 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1636984603666820114149619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2192497030343631378364287175036656747241787327859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3339882930032177265025 : Int) * (182258276288539143490516 : Int) * (2192497030343631378364287175036656747241787327859 : Int) = (608721305833180212839931002682060836906002900 : Int) * 1339351039363761911576961 * 1636984603666820114149619 := rfl
  have hBridge23 : ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH4) = N3.frac (608721305833180212839931002682060836906002900) (2192497030343631378364287175036656747241787327859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2192497030343631378364287175036656747241787327859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15347479212405419648550010225256597230692511295013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2192497030343631378364287175036656747241787327859 + (608721305833180212839931002682060836906002900 : Int) * 7) * (15347479212405419648550010225256597230692511295013 : Int) = (2196758079484463639854166692055431173100129348159 : Int) * 7 * 2192497030343631378364287175036656747241787327859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH4)) = N3.frac (2196758079484463639854166692055431173100129348159) (15347479212405419648550010225256597230692511295013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15347479212405419648550010225256597230692511295013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15347479212405419648550010225256597230692511295013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2196758079484463639854166692055431173100129348159 : Int) * 15347479212405419648550010225256597230692511295013 = (2196758079484463639854166692055431173100129348159 : Int) * 15347479212405419648550010225256597230692511295013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH4)) = q11EdgeS004G027082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 3 2 q11EdgeS004G027082P04LogH4 q11EdgeS004G027082P04LogH3 q11EdgeS004G027082P04LogH4_exact hBridge32
theorem q11EdgeS004G027082P04LogH2_exact : hsum (q11EdgeS004G027082P04LogY ^ 2) 2 4 = q11EdgeS004G027082P04LogH2 := by
  have hBridge1 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt2 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge6 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge8 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogH2 = N3.frac (20592346808804331016598108253770591291302619377870963228081433122319190368) (102778311173744644358543691753200954834942402080315922126937978295624977465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P04LogH3 = N3.frac (2196758079484463639854166692055431173100129348159) (15347479212405419648550010225256597230692511295013) := rfl
  have hInt19 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15347479212405419648550010225256597230692511295013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20555662234748928871708738350640190966988480416063184425387595659124995493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3339882930032177265025 : Int) * (2196758079484463639854166692055431173100129348159 : Int) * (20555662234748928871708738350640190966988480416063184425387595659124995493 : Int) = (7336914811080428977873980626080064862827792361555760538767492638838975 : Int) * 1339351039363761911576961 * 15347479212405419648550010225256597230692511295013 := rfl
  have hBridge23 : ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH3) = N3.frac (7336914811080428977873980626080064862827792361555760538767492638838975) (20555662234748928871708738350640190966988480416063184425387595659124995493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20555662234748928871708738350640190966988480416063184425387595659124995493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102778311173744644358543691753200954834942402080315922126937978295624977465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20555662234748928871708738350640190966988480416063184425387595659124995493 + (7336914811080428977873980626080064862827792361555760538767492638838975 : Int) * 5) * (102778311173744644358543691753200954834942402080315922126937978295624977465 : Int) = (20592346808804331016598108253770591291302619377870963228081433122319190368 : Int) * 5 * 20555662234748928871708738350640190966988480416063184425387595659124995493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH3)) = N3.frac (20592346808804331016598108253770591291302619377870963228081433122319190368) (102778311173744644358543691753200954834942402080315922126937978295624977465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102778311173744644358543691753200954834942402080315922126937978295624977465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102778311173744644358543691753200954834942402080315922126937978295624977465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20592346808804331016598108253770591291302619377870963228081433122319190368 : Int) * 102778311173744644358543691753200954834942402080315922126937978295624977465 = (20592346808804331016598108253770591291302619377870963228081433122319190368 : Int) * 102778311173744644358543691753200954834942402080315922126937978295624977465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH3)) = q11EdgeS004G027082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 2 3 q11EdgeS004G027082P04LogH3 q11EdgeS004G027082P04LogH2 q11EdgeS004G027082P04LogH3_exact hBridge32
theorem q11EdgeS004G027082P04LogH1_exact : hsum (q11EdgeS004G027082P04LogY ^ 2) 1 5 = q11EdgeS004G027082P04LogH1 := by
  have hBridge1 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt2 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge6 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge8 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogH1 = N3.frac (9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431) (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P04LogH2 = N3.frac (20592346808804331016598108253770591291302619377870963228081433122319190368) (102778311173744644358543691753200954834942402080315922126937978295624977465) := rfl
  have hInt19 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102778311173744644358543691753200954834942402080315922126937978295624977465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3339882930032177265025 : Int) * (20592346808804331016598108253770591291302619377870963228081433122319190368 : Int) * (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) = (13755205519205632854631835677909882198604698439193930237865065947842494343472459214222912655840 : Int) * 1339351039363761911576961 * 102778311173744644358543691753200954834942402080315922126937978295624977465 := rfl
  have hBridge23 : ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH2) = N3.frac (13755205519205632854631835677909882198604698439193930237865065947842494343472459214222912655840) (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 + (13755205519205632854631835677909882198604698439193930237865065947842494343472459214222912655840 : Int) * 3) * (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) = (9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431 : Int) * 3 * 27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH2)) = N3.frac (9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431) (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431 : Int) * 27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 = (9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431 : Int) * 27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH2)) = q11EdgeS004G027082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 1 4 q11EdgeS004G027082P04LogH2 q11EdgeS004G027082P04LogH1 q11EdgeS004G027082P04LogH2_exact hBridge32
theorem q11EdgeS004G027082P04LogH0_exact : hsum (q11EdgeS004G027082P04LogY ^ 2) 0 6 = q11EdgeS004G027082P04LogH0 := by
  have hBridge1 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt2 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge6 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge8 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P04LogH0 = N3.frac (36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628) (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P04LogH1 = N3.frac (9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431) (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773) := rfl
  have hInt19 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3339882930032177265025 : Int) * (9190837731826341225088902777513878993989353122894447637380983044753713229788316710709050795201431 : Int) * (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) = (30696322053222450803528460177923961093969135791902733653331261214521345858611238161978654338845306691576213443546250775 : Int) * 1339351039363761911576961 * 27531247578921406776702812825507907335372245273365761121429353936417612206334532754484483647636773 := rfl
  have hBridge23 : ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH1) = N3.frac (30696322053222450803528460177923961093969135791902733653331261214521345858611238161978654338845306691576213443546250775) (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 + (30696322053222450803528460177923961093969135791902733653331261214521345858611238161978654338845306691576213443546250775 : Int) * 1) * (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) = (36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628 : Int) * 1 * 36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH1)) = N3.frac (36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628) (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628 : Int) * 36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 = (36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628 : Int) * 36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P04LogY ^ 2) * q11EdgeS004G027082P04LogH1)) = q11EdgeS004G027082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 0 5 q11EdgeS004G027082P04LogH1 q11EdgeS004G027082P04LogH0 q11EdgeS004G027082P04LogH1_exact hBridge32
theorem q11EdgeS004G027082P04LogP0_exact : (q11EdgeS004G027082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P04LogP0 := by
  have hBridge1 : q11EdgeS004G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P04LogP1_exact : (q11EdgeS004G027082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P04LogP1 := by
  have hBridge1 : q11EdgeS004G027082P04LogP1 = N3.frac (3339882930032177265025) (1339351039363761911576961) := rfl
  have hBridge2 : q11EdgeS004G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt4 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge8 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge10 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3339882930032177265025 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1 * 1339351039363761911576961 := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogP0 * (q11EdgeS004G027082P04LogY ^ 2)) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3339882930032177265025 : Int) * 1339351039363761911576961 = (3339882930032177265025 : Int) * 1339351039363761911576961 := rfl
  have hBridge19 : (q11EdgeS004G027082P04LogP0 * (q11EdgeS004G027082P04LogY ^ 2)) = q11EdgeS004G027082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 0 q11EdgeS004G027082P04LogP0 q11EdgeS004G027082P04LogP1 q11EdgeS004G027082P04LogP0_exact hBridge19
theorem q11EdgeS004G027082P04LogP2_exact : (q11EdgeS004G027082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P04LogP2 := by
  have hBridge1 : q11EdgeS004G027082P04LogP2 = N3.frac (11154817986320321496383202422884489088250625) (1793861206644789309570780415939082793197825995521) := rfl
  have hBridge2 : q11EdgeS004G027082P04LogP1 = N3.frac (3339882930032177265025) (1339351039363761911576961) := rfl
  have hBridge3 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt4 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge8 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge10 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge9.trans hBridge8
  have hInt11 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1793861206644789309570780415939082793197825995521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3339882930032177265025 : Int) * (3339882930032177265025 : Int) * (1793861206644789309570780415939082793197825995521 : Int) = (11154817986320321496383202422884489088250625 : Int) * 1339351039363761911576961 * 1339351039363761911576961 := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogP1 * (q11EdgeS004G027082P04LogY ^ 2)) = N3.frac (11154817986320321496383202422884489088250625) (1793861206644789309570780415939082793197825995521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1793861206644789309570780415939082793197825995521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1793861206644789309570780415939082793197825995521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11154817986320321496383202422884489088250625 : Int) * 1793861206644789309570780415939082793197825995521 = (11154817986320321496383202422884489088250625 : Int) * 1793861206644789309570780415939082793197825995521 := rfl
  have hBridge19 : (q11EdgeS004G027082P04LogP1 * (q11EdgeS004G027082P04LogY ^ 2)) = q11EdgeS004G027082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 1 q11EdgeS004G027082P04LogP1 q11EdgeS004G027082P04LogP2 q11EdgeS004G027082P04LogP1_exact hBridge19
theorem q11EdgeS004G027082P04LogP3_exact : (q11EdgeS004G027082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P04LogP3 := by
  have hBridge1 : q11EdgeS004G027082P04LogP3 = N3.frac (37255786180127146812533780320258873350938902329685610974246890625) (2402609871594030647342579807217684658479173035643748828941407284832791681) := rfl
  have hBridge2 : q11EdgeS004G027082P04LogP2 = N3.frac (11154817986320321496383202422884489088250625) (1793861206644789309570780415939082793197825995521) := rfl
  have hBridge3 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt4 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge8 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge10 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge9.trans hBridge8
  have hInt11 : (1793861206644789309570780415939082793197825995521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2402609871594030647342579807217684658479173035643748828941407284832791681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11154817986320321496383202422884489088250625 : Int) * (3339882930032177265025 : Int) * (2402609871594030647342579807217684658479173035643748828941407284832791681 : Int) = (37255786180127146812533780320258873350938902329685610974246890625 : Int) * 1793861206644789309570780415939082793197825995521 * 1339351039363761911576961 := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogP2 * (q11EdgeS004G027082P04LogY ^ 2)) = N3.frac (37255786180127146812533780320258873350938902329685610974246890625) (2402609871594030647342579807217684658479173035643748828941407284832791681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2402609871594030647342579807217684658479173035643748828941407284832791681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2402609871594030647342579807217684658479173035643748828941407284832791681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37255786180127146812533780320258873350938902329685610974246890625 : Int) * 2402609871594030647342579807217684658479173035643748828941407284832791681 = (37255786180127146812533780320258873350938902329685610974246890625 : Int) * 2402609871594030647342579807217684658479173035643748828941407284832791681 := rfl
  have hBridge19 : (q11EdgeS004G027082P04LogP2 * (q11EdgeS004G027082P04LogY ^ 2)) = q11EdgeS004G027082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 2 q11EdgeS004G027082P04LogP2 q11EdgeS004G027082P04LogP3 q11EdgeS004G027082P04LogP2_exact hBridge19
theorem q11EdgeS004G027082P04LogP4_exact : (q11EdgeS004G027082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P04LogP4 := by
  have hBridge1 : q11EdgeS004G027082P04LogP4 = N3.frac (124429964307935352174418166531186527726962838508275275252352743433261921899422812890625) (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441) := rfl
  have hBridge2 : q11EdgeS004G027082P04LogP3 = N3.frac (37255786180127146812533780320258873350938902329685610974246890625) (2402609871594030647342579807217684658479173035643748828941407284832791681) := rfl
  have hBridge3 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt4 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge8 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge10 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge9.trans hBridge8
  have hInt11 : (2402609871594030647342579807217684658479173035643748828941407284832791681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37255786180127146812533780320258873350938902329685610974246890625 : Int) * (3339882930032177265025 : Int) * (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 : Int) = (124429964307935352174418166531186527726962838508275275252352743433261921899422812890625 : Int) * 2402609871594030647342579807217684658479173035643748828941407284832791681 * 1339351039363761911576961 := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogP3 * (q11EdgeS004G027082P04LogY ^ 2)) = N3.frac (124429964307935352174418166531186527726962838508275275252352743433261921899422812890625) (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124429964307935352174418166531186527726962838508275275252352743433261921899422812890625 : Int) * 3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 = (124429964307935352174418166531186527726962838508275275252352743433261921899422812890625 : Int) * 3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 := rfl
  have hBridge19 : (q11EdgeS004G027082P04LogP3 * (q11EdgeS004G027082P04LogY ^ 2)) = q11EdgeS004G027082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 3 q11EdgeS004G027082P04LogP3 q11EdgeS004G027082P04LogP4 q11EdgeS004G027082P04LogP3_exact hBridge19
theorem q11EdgeS004G027082P04LogP5_exact : (q11EdgeS004G027082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P04LogP5 := by
  have hBridge1 : q11EdgeS004G027082P04LogP5 = N3.frac (415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625) (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801) := rfl
  have hBridge2 : q11EdgeS004G027082P04LogP4 = N3.frac (124429964307935352174418166531186527726962838508275275252352743433261921899422812890625) (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441) := rfl
  have hBridge3 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt4 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge8 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge10 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge9.trans hBridge8
  have hInt11 : (3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124429964307935352174418166531186527726962838508275275252352743433261921899422812890625 : Int) * (3339882930032177265025 : Int) * (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 : Int) = (415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625 : Int) * 3217938028705099493380848252332093065173379317666127923283950460100759868272867464809874712061441 * 1339351039363761911576961 := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogP4 * (q11EdgeS004G027082P04LogY ^ 2)) = N3.frac (415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625) (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625 : Int) * 4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 = (415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625 : Int) * 4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 := rfl
  have hBridge19 : (q11EdgeS004G027082P04LogP4 * (q11EdgeS004G027082P04LogY ^ 2)) = q11EdgeS004G027082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 4 q11EdgeS004G027082P04LogP4 q11EdgeS004G027082P04LogP5 q11EdgeS004G027082P04LogP4_exact hBridge19
theorem q11EdgeS004G027082P04LogP6_exact : (q11EdgeS004G027082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P04LogP6 := by
  have hBridge1 : q11EdgeS004G027082P04LogP6 = N3.frac (1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625) (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761) := rfl
  have hBridge2 : q11EdgeS004G027082P04LogP5 = N3.frac (415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625) (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801) := rfl
  have hBridge3 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hInt4 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge8 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge10 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge9.trans hBridge8
  have hInt11 : (4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415581513776586362209465343616890159970903458908515249649391419318870865151113326887180973776162626962890625 : Int) * (3339882930032177265025 : Int) * (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 : Int) = (1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625 : Int) * 4309948643354350119715977319599395139754500272788332243054876198604678822002181178147642685866863997481413651319432060801 * 1339351039363761911576961 := rfl
  have hBridge15 : (q11EdgeS004G027082P04LogP5 * (q11EdgeS004G027082P04LogY ^ 2)) = N3.frac (1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625) (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625 : Int) * 5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 = (1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625 : Int) * 5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 := rfl
  have hBridge19 : (q11EdgeS004G027082P04LogP5 * (q11EdgeS004G027082P04LogY ^ 2)) = q11EdgeS004G027082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04LogY ^ 2) 5 q11EdgeS004G027082P04LogP5 q11EdgeS004G027082P04LogP6 q11EdgeS004G027082P04LogP5_exact hBridge19
def q11EdgeS004G027082P04LogPositive : QI := ⟨((872026402989 : Rat) / 1099511627776), ((872026402991 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P04LogPositive_exact : logPos q11EdgeS004G027082P04LogArgument q11EdgeS004G027082P04LogK = q11EdgeS004G027082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P04LogArgument q11EdgeS004G027082P04LogK q11EdgeS004G027082P04LogDown q11EdgeS004G027082P04LogUp q11EdgeS004G027082P04LogY q11EdgeS004G027082P04LogH0 q11EdgeS004G027082P04LogP6 q11EdgeS004G027082P04LogPositive
    q11EdgeS004G027082P04LogDown_exact q11EdgeS004G027082P04LogUp_exact q11EdgeS004G027082P04LogY_exact q11EdgeS004G027082P04LogH0_exact q11EdgeS004G027082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P04LogDown = N3.frac (607547534143) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G027082P04LogUp = N3.frac (1215095068287) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P04LogY = N3.frac (57791720255) (1157303348031) := rfl
  have hBridge7 : q11EdgeS004G027082P04LogH0 = N3.frac (36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628) (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853) := rfl
  have hBridge8 : q11EdgeS004G027082P04LogP6 = N3.frac (1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625) (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (607547534143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607547534142 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1157303348031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157303348030 rfl
  have hInt15 : (0 : Int) * 1157303348031 ≤ (57791720255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57791720255 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G027082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57791720255 : Int) * (36904701381862662363929112194528304601215804802980967479789494293721217934099494651202921633422015062921448563620909437628 : Int) * (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 : Int) = (2132786178354918914165708254596688921192893124058561462681246820510655429805367020219188046277412752874752578428151168088086746755140 : Int) * 1157303348031 * 36874005059809439913125583734350380640121835667189064746136163032506696588240883413040942979083169756229872350177363186853 := rfl
  have hBridge21 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0) = N3.frac (2132786178354918914165708254596688921192893124058561462681246820510655429805367020219188046277412752874752578428151168088086746755140) (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2132786178354918914165708254596688921192893124058561462681246820510655429805367020219188046277412752874752578428151168088086746755140 : Int) * (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 : Int) = (4265572356709837828331416509193377842385786248117122925362493641021310859610734040438376092554825505749505156856302336176173493510280 : Int) * 1 * 42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) = N3.frac (4265572356709837828331416509193377842385786248117122925362493641021310859610734040438376092554825505749505156856302336176173493510280) (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6680573150590772708509961584598322141239786392308517174924780910111923911598616604404691761468009859916103800889659480717871259026062232686936606269214806591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57791720255 : Int) * (1387993603899352901322470293589250515896903125830204920834679378688791535421919483777724180328841479165649301769816392480712890625 : Int) * (6680573150590772708509961584598322141239786392308517174924780910111923911598616604404691761468009859916103800889659480717871259026062232686936606269214806591 : Int) = (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375 : Int) * 1157303348031 * 5772534195081084435316476736835216830633323866059431926120150237742334133667955349474185696068953308979769968064834987160048701789550791942805761 := rfl
  have hBridge31 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) = N3.frac (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375) (6680573150590772708509961584598322141239786392308517174924780910111923911598616604404691761468009859916103800889659480717871259026062232686936606269214806591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1157303348031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57791720255 : Int) * (57791720255 : Int) * (1339351039363761911576961 : Int) = (3339882930032177265025 : Int) * 1157303348031 * 1157303348031 := rfl
  have hBridge36 : (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) = N3.frac (3339882930032177265025) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G027082P04LogY ^ 2) = (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogY) := pow_two q11EdgeS004G027082P04LogY
  have hBridge38 : (q11EdgeS004G027082P04LogY ^ 2) = N3.frac (3339882930032177265025) (1339351039363761911576961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1339351039363761911576961 - (3339882930032177265025 : Int) * 1) * (1339351039363761911576961 : Int) = (1336011156433729734311936 : Int) * 1 * 1339351039363761911576961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2)) = N3.frac (1336011156433729734311936) (1339351039363761911576961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6680573150590772708509961584598322141239786392308517174924780910111923911598616604404691761468009859916103800889659480717871259026062232686936606269214806591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1339351039363761911576961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6663914088423554371466941623976896543430207481551724664701506247093635241399401346084522724984192893980765732292826647438098568014053366468591514942036770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1336011156433729734311936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375 : Int) * 1339351039363761911576961 * (6663914088423554371466941623976896543430207481551724664701506247093635241399401346084522724984192893980765732292826647438098568014053366468591514942036770816 : Int) = (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375 : Int) * 6680573150590772708509961584598322141239786392308517174924780910111923911598616604404691761468009859916103800889659480717871259026062232686936606269214806591 * (1336011156433729734311936 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))) = N3.frac (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375) (6663914088423554371466941623976896543430207481551724664701506247093635241399401346084522724984192893980765732292826647438098568014053366468591514942036770816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6663914088423554371466941623976896543430207481551724664701506247093635241399401346084522724984192893980765732292826647438098568014053366468591514942036770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375 : Int) * (3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 : Int) = (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375 : Int) * 1 * 6663914088423554371466941623976896543430207481551724664701506247093635241399401346084522724984192893980765732292826647438098568014053366468591514942036770816 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2)))) = N3.frac (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375) (3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G027082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G027082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G027082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1215095068287 : Int) * 549755813888 - (607547534143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G027082P04LogUp - q11EdgeS004G027082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1215095068286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (607547534143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1215095068286 : Int) = (1 : Int) * 1099511627776 * (607547534143 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G027082P04LogUp - q11EdgeS004G027082P04LogDown) / q11EdgeS004G027082P04LogDown) = N3.frac (1) (1215095068286) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4265572356709837828331416509193377842385786248117122925362493641021310859610734040438376092554825505749505156856302336176173493510280 : Int) * 3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 - (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375 : Int) * 42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443) * (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) = (2331348650648042312456921575409604681539783928987281105517716861602433854027229965458088807121584366537078237652522649812765084979436574666429536458309976135 : Int) * 42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 * 3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) = N3.frac (2331348650648042312456921575409604681539783928987281105517716861602433854027229965458088807121584366537078237652522649812765084979436574666429536458309976135) (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G027082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2331348650648042312456921575409604681539783928987281105517716861602433854027229965458088807121584366537078237652522649812765084979436574666429536458309976135 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856) * (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 : Int) = (8820583852407331033997810614581706528535670605667805477850298263632333614122960163002032594014926273126148431668140217694429812543537688216865197047201702458074999175857651 : Int) * 23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) + ((q11EdgeS004G027082P04LogK : Rat) * L2.lo)) = N3.frac (8820583852407331033997810614581706528535670605667805477850298263632333614122960163002032594014926273126148431668140217694429812543537688216865197047201702458074999175857651) (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4265572356709837828331416509193377842385786248117122925362493641021310859610734040438376092554825505749505156856302336176173493510280 : Int) * 3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 + (80214538072280680048750822752657685689828255868814267414202211755799849119115494201616246430113580672181615253317305356958644857972412109375 : Int) * 42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443) * (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) = (2331348650648043435460454587339125364051302466194880763113299025002177652858194546655976474738503189164528259242652060355378631421711572087457548072079507385 : Int) * 42674409511029499210319159837524931215652245345387495285375012548524053847999059398625417556574315561688753390916016852812424742636443 * 3331957044211777185733470811988448271715103740775862332350753123546817620699700673042261362492096446990382866146413323719049284007026683234295757471018385408 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) = N3.frac (2331348650648043435460454587339125364051302466194880763113299025002177652858194546655976474738503189164528259242652060355378631421711572087457548072079507385) (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1215095068286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2331348650648043435460454587339125364051302466194880763113299025002177652858194546655976474738503189164528259242652060355378631421711572087457548072079507385 : Int) * 1215095068286 + (1 : Int) * 23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856) * (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) = (2331348650667238393878302994071881233782436095616296131882540248569099646096577136551173452034825730102285096900011578576236121606889496614337695336369405881 : Int) * 23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 * 1215095068286 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) + ((q11EdgeS004G027082P04LogUp - q11EdgeS004G027082P04LogDown) / q11EdgeS004G027082P04LogDown)) = N3.frac (2331348650667238393878302994071881233782436095616296131882540248569099646096577136551173452034825730102285096900011578576236121606889496614337695336369405881) (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G027082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2331348650667238393878302994071881233782436095616296131882540248569099646096577136551173452034825730102285096900011578576236121606889496614337695336369405881 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856) * (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 : Int) = (8820583852416484438922539541226870537888729641118232611537712963736139551125047967299438012534012761981750070836371039252620976889506800238283531944294815655706868636105229 : Int) * 23323699309482440300134295683919137902005726185431036326455271864827723344897904711295829537444675128932680063024893266033344988049186782640070302297128697856 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) + ((q11EdgeS004G027082P04LogUp - q11EdgeS004G027082P04LogDown) / q11EdgeS004G027082P04LogDown)) + ((q11EdgeS004G027082P04LogK : Rat) * L2.hi)) = N3.frac (8820583852416484438922539541226870537888729641118232611537712963736139551125047967299438012534012761981750070836371039252620976889506800238283531944294815655706868636105229) (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (872026402989 : Int) * 11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 ≤ (8820583852407331033997810614581706528535670605667805477850298263632333614122960163002032594014926273126148431668140217694429812543537688216865197047201702458074999175857651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5551334989956269493821359952563950648602789824971430973396443461475044438332048537798775821390285711337036304235379716737928037503116794803735418297070739337104331873714176 rfl
  have hInt114 : (8820583852407331033997810614581706528535670605667805477850298263632333614122960163002032594014926273126148431668140217694429812543537688216865197047201702458074999175857651 : Int) * 1099511627776 < ((872026402989 : Int)+1) * 11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5570271507561526212037965305652496181195778035360598524920927842477994418602453449322724926979253134169956065905121909292681564494824595539010506794257260662895668126285823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) + ((q11EdgeS004G027082P04LogK : Rat) * L2.lo))) = N3.frac (872026402989) 1099511627776 := root129_rdn_cert (872026402989 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((872026402991 : Int)-1) * 11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 < (8820583852416484438922539541226870537888729641118232611537712963736139551125047967299438012534012761981750070836371039252620976889506800238283531944294815655706868636105229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4494003640920030679139613376619932571927849079766703551365614123500476794915506280000595759171788563505313251635437906924551218392138583415343835773387917987861342615240703 rfl
  have hInt118 : (8820583852416484438922539541226870537888729641118232611537712963736139551125047967299438012534012761981750070836371039252620976889506800238283531944294815655706868636105229 : Int) * 1099511627776 ≤ (872026402991 : Int) * 11121606497517795705859325258216446829798567860332029498317371303953038856934501987121500748369538845506992370140501626030609601997941390342745925091328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6627602856597765026719711881596514257870718780565325946951757180452562062018995707120904989197750282001679118505063719106058383605802806927402089317940082012138657384759296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) + ((q11EdgeS004G027082P04LogUp - q11EdgeS004G027082P04LogDown) / q11EdgeS004G027082P04LogDown)) + ((q11EdgeS004G027082P04LogK : Rat) * L2.hi))) = N3.frac (872026402991) 1099511627776 := root129_rup_cert (872026402991 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G027082P04LogPositive.lo = N3.frac (872026402989) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G027082P04LogPositive.hi = N3.frac (872026402991) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (872026402989 : Int) * 1099511627776 = (872026402989 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) + ((q11EdgeS004G027082P04LogK : Rat) * L2.lo))) = q11EdgeS004G027082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (872026402991 : Int) * 1099511627776 = (872026402991 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P04LogY * q11EdgeS004G027082P04LogP6) / ((1 : Rat) - (q11EdgeS004G027082P04LogY ^ 2))))) + ((q11EdgeS004G027082P04LogUp - q11EdgeS004G027082P04LogDown) / q11EdgeS004G027082P04LogDown)) + ((q11EdgeS004G027082P04LogK : Rat) * L2.hi))) = q11EdgeS004G027082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G027082P04LogValue : QI := ⟨((872026402989 : Rat) / 1099511627776), ((872026402991 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P04LogValue_exact : logI q11EdgeS004G027082P04LogArgument = q11EdgeS004G027082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P04LogArgument q11EdgeS004G027082P04LogK q11EdgeS004G027082P04LogPositive q11EdgeS004G027082P04LogValue q11EdgeS004G027082P04LogK_exact q11EdgeS004G027082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P04LogArgument = N3.frac (81794821323116616714518113217867984131280201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (81794821323116616714518113217867984131280201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81794821323116616714518113217867984131280200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P04LogPositive.lo = N3.frac (872026402989) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G027082P04LogPositive.hi = N3.frac (872026402991) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082P04LogValue.lo = N3.frac (872026402989) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G027082P04LogValue.hi = N3.frac (872026402991) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (872026402989 : Int) * 1099511627776 = (872026402989 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G027082P04LogPositive.lo = q11EdgeS004G027082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (872026402991 : Int) * 1099511627776 = (872026402991 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082P04LogPositive.hi = q11EdgeS004G027082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P04AtanMagnitude : Rat := ((7306769761745141978851 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082P04AtanReduced : Rat := ((5329722035150000000000 : Rat) / 7306769761745141978851)
def q11EdgeS004G027082P04AtanRatio : Rat := ((-601421144635425936553 : Rat) / 45216245152430567915404)
def q11EdgeS004G027082P04AtanDown : Rat := ((-3656150237 : Rat) / 274877906944)
def q11EdgeS004G027082P04AtanUp : Rat := ((-14624600947 : Rat) / 1099511627776)
def q11EdgeS004G027082P04AtanIndex : Nat := 3
theorem q11EdgeS004G027082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P04AtanArgument = q11EdgeS004G027082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P04AtanArgument = N3.frac (7306769761745141978851) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (7306769761745141978851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7306769761745141978851 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P04AtanMagnitude = N3.frac (7306769761745141978851) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7306769761745141978851 : Int) * 5329722035150000000000 = (7306769761745141978851 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P04AtanArgument = q11EdgeS004G027082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P04AtanMagnitude = q11EdgeS004G027082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P04AtanMagnitude = N3.frac (7306769761745141978851) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (7306769761745141978851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1977047726595141978850 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (7306769761745141978851 : Int) = (5329722035150000000000 : Int) * 1 * (7306769761745141978851 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082P04AtanMagnitude) = N3.frac (5329722035150000000000) (7306769761745141978851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082P04AtanReduced = N3.frac (5329722035150000000000) (7306769761745141978851) := rfl
  have hInt14 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 7306769761745141978851 = (5329722035150000000000 : Int) * 7306769761745141978851 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082P04AtanMagnitude) = q11EdgeS004G027082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082P04AtanIndex_exact : atIdx q11EdgeS004G027082P04AtanReduced = q11EdgeS004G027082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P04AtanReduced = N3.frac (5329722035150000000000) (7306769761745141978851) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7306769761745141978851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7306769761745141978850 rfl
  have hInt12 : (1 : Int) * 7306769761745141978851 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35331006519454858021149 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7306769761745141978851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7306769761745141978850 rfl
  have hInt24 : (3 : Int) * 7306769761745141978851 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20717466995964574063447 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7306769761745141978851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7306769761745141978850 rfl
  have hInt36 : (5 : Int) * 7306769761745141978851 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6103927472474290105745 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G027082P04AtanIndex]
theorem q11EdgeS004G027082P04AtanRatio_exact : (q11EdgeS004G027082P04AtanReduced - (q11EdgeS004G027082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P04AtanReduced * ((q11EdgeS004G027082P04AtanIndex : Rat) / 4)) = q11EdgeS004G027082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P04AtanReduced = N3.frac (5329722035150000000000) (7306769761745141978851) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G027082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G027082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29227079046980567915404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 4 - (3 : Int) * 7306769761745141978851) * (29227079046980567915404 : Int) = (-601421144635425936553 : Int) * 7306769761745141978851 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082P04AtanReduced - ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-601421144635425936553) (29227079046980567915404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (3 : Int) * (7306769761745141978851 : Int) = (3997291526362500000000 : Int) * 7306769761745141978851 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082P04AtanReduced * ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3997291526362500000000) (7306769761745141978851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7306769761745141978851 + (3997291526362500000000 : Int) * 1) * (7306769761745141978851 : Int) = (11304061288107641978851 : Int) * 1 * 7306769761745141978851 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P04AtanReduced * ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11304061288107641978851) (7306769761745141978851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29227079046980567915404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7306769761745141978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45216245152430567915404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11304061288107641978851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-601421144635425936553 : Int) * 7306769761745141978851 * (45216245152430567915404 : Int) = (-601421144635425936553 : Int) * 29227079046980567915404 * (11304061288107641978851 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P04AtanReduced - ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P04AtanReduced * ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-601421144635425936553) (45216245152430567915404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P04AtanRatio = N3.frac (-601421144635425936553) (45216245152430567915404) := rfl
  have hInt35 : (45216245152430567915404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45216245152430567915404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-601421144635425936553 : Int) * 45216245152430567915404 = (-601421144635425936553 : Int) * 45216245152430567915404 := rfl
  have hBridge38 : ((q11EdgeS004G027082P04AtanReduced - ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P04AtanReduced * ((q11EdgeS004G027082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P04AtanDown_exact : rdn q11EdgeS004G027082P04AtanRatio = q11EdgeS004G027082P04AtanDown := by
  have hBridge1 : q11EdgeS004G027082P04AtanRatio = N3.frac (-601421144635425936553) (45216245152430567915404) := rfl
  have hInt2 : 0 < (45216245152430567915404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14624600948 : Int) * 45216245152430567915404 ≤ (-601421144635425936553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4234186465317393706864 rfl
  have hInt4 : (-601421144635425936553 : Int) * 1099511627776 < ((-14624600948 : Int)+1) * 45216245152430567915404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40982058687113174208539 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P04AtanRatio) = N3.frac (-14624600948) 1099511627776 := root129_rdn_cert (-14624600948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14624600948 : Int) * 274877906944 = (-3656150237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P04AtanRatio) = q11EdgeS004G027082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P04AtanUp_exact : rup q11EdgeS004G027082P04AtanRatio = q11EdgeS004G027082P04AtanUp := by
  have hBridge1 : q11EdgeS004G027082P04AtanRatio = N3.frac (-601421144635425936553) (45216245152430567915404) := rfl
  have hInt2 : 0 < (45216245152430567915404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14624600947 : Int)-1) * 45216245152430567915404 < (-601421144635425936553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4234186465317393706863 rfl
  have hInt4 : (-601421144635425936553 : Int) * 1099511627776 ≤ (-14624600947 : Int) * 45216245152430567915404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40982058687113174208540 rfl
  have hBridge5 : (rup q11EdgeS004G027082P04AtanRatio) = N3.frac (-14624600947) 1099511627776 := root129_rup_cert (-14624600947 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P04AtanUp = N3.frac (-14624600947) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14624600947 : Int) * 1099511627776 = (-14624600947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P04AtanRatio) = q11EdgeS004G027082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P04AtanH0 : Rat := ((8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G027082P04AtanH1 : Rat := ((37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G027082P04AtanH2 : Rat := ((298894118135165991884282718449037893153598002484508379513765181495048253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G027082P04AtanH3 : Rat := ((565112326429438105140653922886362891721074477679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G027082P04AtanH4 : Rat := ((831016194074057921204975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G027082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P04AtanP1 : Rat := ((13367434555515156169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G027082P04AtanP2 : Rat := ((178688306595980680774689425468458756561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G027082P04AtanP3 : Rat := ((2388604244257598959771090433706073601634986608719468374809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G027082P04AtanP4 : Rat := ((31929510914139192867905014082806565040649393839009197692365741448678260546721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G027082P04AtanP5 : Rat := ((426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G027082P04AtanP6 : Rat := ((5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G027082P04AtanH6_exact : hsum (-q11EdgeS004G027082P04AtanDown ^ 2) 6 0 = q11EdgeS004G027082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge8 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (-13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P04AtanH5_exact : hsum (-q11EdgeS004G027082P04AtanDown ^ 2) 5 1 = q11EdgeS004G027082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge8 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (-13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13367434555515156169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH6)) = q11EdgeS004G027082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P04AtanDown ^ 2) 5 0 q11EdgeS004G027082P04AtanH6 q11EdgeS004G027082P04AtanH5 q11EdgeS004G027082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_095b2c141564df90 : q11EdgeS004G027082P04AtanH4 = N3.frac (831016194074057921204975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanH4_exact : hsum (-q11EdgeS004G027082P04AtanDown ^ 2) 4 2 = q11EdgeS004G027082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge8 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (-13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P04AtanH4 = N3.frac (831016194074057921204975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_095b2c141564df90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13367434555515156169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-13367434555515156169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH5) = N3.frac (-13367434555515156169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-13367434555515156169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831016194074057921204975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH5)) = N3.frac (831016194074057921204975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831016194074057921204975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831016194074057921204975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH5)) = q11EdgeS004G027082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P04AtanDown ^ 2) 4 1 q11EdgeS004G027082P04AtanH5 q11EdgeS004G027082P04AtanH4 q11EdgeS004G027082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_995722ccc6cd38be : q11EdgeS004G027082P04AtanH3 = N3.frac (565112326429438105140653922886362891721074477679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanH3_exact : hsum (-q11EdgeS004G027082P04AtanDown ^ 2) 3 3 = q11EdgeS004G027082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge8 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (-13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P04AtanH3 = N3.frac (565112326429438105140653922886362891721074477679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_995722ccc6cd38be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P04AtanH4 = N3.frac (831016194074057921204975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_095b2c141564df90
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13367434555515156169 : Int) * (831016194074057921204975 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-11108554588858251203903002233883183784740775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH4) = N3.frac (-11108554588858251203903002233883183784740775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-11108554588858251203903002233883183784740775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565112326429438105140653922886362891721074477679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH4)) = N3.frac (565112326429438105140653922886362891721074477679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565112326429438105140653922886362891721074477679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565112326429438105140653922886362891721074477679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH4)) = q11EdgeS004G027082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P04AtanDown ^ 2) 3 2 q11EdgeS004G027082P04AtanH4 q11EdgeS004G027082P04AtanH3 q11EdgeS004G027082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a06a2076d534c2e0 : q11EdgeS004G027082P04AtanH2 = N3.frac (298894118135165991884282718449037893153598002484508379513765181495048253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanH2_exact : hsum (-q11EdgeS004G027082P04AtanDown ^ 2) 2 4 = q11EdgeS004G027082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge8 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (-13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P04AtanH2 = N3.frac (298894118135165991884282718449037893153598002484508379513765181495048253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a06a2076d534c2e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P04AtanH3 = N3.frac (565112326429438105140653922886362891721074477679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_995722ccc6cd38be
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13367434555515156169 : Int) * (565112326429438105140653922886362891721074477679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-7554102040060431797028967167154351138130974524297631342329789651751 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH3) = N3.frac (-7554102040060431797028967167154351138130974524297631342329789651751) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-7554102040060431797028967167154351138130974524297631342329789651751 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298894118135165991884282718449037893153598002484508379513765181495048253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH3)) = N3.frac (298894118135165991884282718449037893153598002484508379513765181495048253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298894118135165991884282718449037893153598002484508379513765181495048253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298894118135165991884282718449037893153598002484508379513765181495048253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH3)) = q11EdgeS004G027082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P04AtanDown ^ 2) 2 3 q11EdgeS004G027082P04AtanH3 q11EdgeS004G027082P04AtanH2 q11EdgeS004G027082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ce31cdbffac9bfa : q11EdgeS004G027082P04AtanH1 = N3.frac (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanH1_exact : hsum (-q11EdgeS004G027082P04AtanDown ^ 2) 1 5 = q11EdgeS004G027082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge8 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (-13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P04AtanH1 = N3.frac (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8ce31cdbffac9bfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P04AtanH2 = N3.frac (298894118135165991884282718449037893153598002484508379513765181495048253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a06a2076d534c2e0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13367434555515156169 : Int) * (298894118135165991884282718449037893153598002484508379513765181495048253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-3995447563200247189409955908543197315994915843763232040025330603911463932209161165485622757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH2) = N3.frac (-3995447563200247189409955908543197315994915843763232040025330603911463932209161165485622757) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-3995447563200247189409955908543197315994915843763232040025330603911463932209161165485622757 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH2)) = N3.frac (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH2)) = q11EdgeS004G027082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P04AtanDown ^ 2) 1 4 q11EdgeS004G027082P04AtanH2 q11EdgeS004G027082P04AtanH1 q11EdgeS004G027082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf5157a7ffa2e0f7 : q11EdgeS004G027082P04AtanH0 = N3.frac (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanH0_exact : hsum (-q11EdgeS004G027082P04AtanDown ^ 2) 0 6 = q11EdgeS004G027082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge8 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (-13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P04AtanH0 = N3.frac (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bf5157a7ffa2e0f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P04AtanH1 = N3.frac (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8ce31cdbffac9bfa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13367434555515156169 : Int) * (37640429395098102627051466365896765218915140999102738679715850173465054955694253169103697885723 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-503155976580462824078477775191429362128936125223771943395561332485630055083661596993944945693805641524807460475187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH1) = N3.frac (-503155976580462824078477775191429362128936125223771943395561332485630055083661596993944945693805641524807460475187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-503155976580462824078477775191429362128936125223771943395561332485630055083661596993944945693805641524807460475187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH1)) = N3.frac (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P04AtanDown ^ 2)) * q11EdgeS004G027082P04AtanH1)) = q11EdgeS004G027082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P04AtanDown ^ 2) 0 5 q11EdgeS004G027082P04AtanH1 q11EdgeS004G027082P04AtanH0 q11EdgeS004G027082P04AtanH1_exact hBridge33
theorem q11EdgeS004G027082P04AtanP0_exact : (q11EdgeS004G027082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d235e613ed5ed57 : q11EdgeS004G027082P04AtanP1 = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanP1_exact : (q11EdgeS004G027082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P04AtanP1 = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3d235e613ed5ed57
  have hBridge2 : q11EdgeS004G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge10 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13367434555515156169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04AtanP0 * (q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13367434555515156169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (13367434555515156169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P04AtanP0 * (q11EdgeS004G027082P04AtanDown ^ 2)) = q11EdgeS004G027082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04AtanDown ^ 2) 0 q11EdgeS004G027082P04AtanP0 q11EdgeS004G027082P04AtanP1 q11EdgeS004G027082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a01bbf559b653cae : q11EdgeS004G027082P04AtanP2 = N3.frac (178688306595980680774689425468458756561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanP2_exact : (q11EdgeS004G027082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P04AtanP2 = N3.frac (178688306595980680774689425468458756561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a01bbf559b653cae
  have hBridge2 : q11EdgeS004G027082P04AtanP1 = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3d235e613ed5ed57
  have hBridge3 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge10 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13367434555515156169 : Int) * (13367434555515156169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (178688306595980680774689425468458756561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04AtanP1 * (q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (178688306595980680774689425468458756561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178688306595980680774689425468458756561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (178688306595980680774689425468458756561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P04AtanP1 * (q11EdgeS004G027082P04AtanDown ^ 2)) = q11EdgeS004G027082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04AtanDown ^ 2) 1 q11EdgeS004G027082P04AtanP1 q11EdgeS004G027082P04AtanP2 q11EdgeS004G027082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9750fa3bc9d109e : q11EdgeS004G027082P04AtanP3 = N3.frac (2388604244257598959771090433706073601634986608719468374809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanP3_exact : (q11EdgeS004G027082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P04AtanP3 = N3.frac (2388604244257598959771090433706073601634986608719468374809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d9750fa3bc9d109e
  have hBridge2 : q11EdgeS004G027082P04AtanP2 = N3.frac (178688306595980680774689425468458756561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a01bbf559b653cae
  have hBridge3 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge10 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178688306595980680774689425468458756561 : Int) * (13367434555515156169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2388604244257598959771090433706073601634986608719468374809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04AtanP2 * (q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (2388604244257598959771090433706073601634986608719468374809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2388604244257598959771090433706073601634986608719468374809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2388604244257598959771090433706073601634986608719468374809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P04AtanP2 * (q11EdgeS004G027082P04AtanDown ^ 2)) = q11EdgeS004G027082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04AtanDown ^ 2) 2 q11EdgeS004G027082P04AtanP2 q11EdgeS004G027082P04AtanP3 q11EdgeS004G027082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b429a4d3273aac59 : q11EdgeS004G027082P04AtanP4 = N3.frac (31929510914139192867905014082806565040649393839009197692365741448678260546721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanP4_exact : (q11EdgeS004G027082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P04AtanP4 = N3.frac (31929510914139192867905014082806565040649393839009197692365741448678260546721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b429a4d3273aac59
  have hBridge2 : q11EdgeS004G027082P04AtanP3 = N3.frac (2388604244257598959771090433706073601634986608719468374809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d9750fa3bc9d109e
  have hBridge3 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge10 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2388604244257598959771090433706073601634986608719468374809 : Int) * (13367434555515156169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (31929510914139192867905014082806565040649393839009197692365741448678260546721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04AtanP3 * (q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (31929510914139192867905014082806565040649393839009197692365741448678260546721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31929510914139192867905014082806565040649393839009197692365741448678260546721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (31929510914139192867905014082806565040649393839009197692365741448678260546721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P04AtanP3 * (q11EdgeS004G027082P04AtanDown ^ 2)) = q11EdgeS004G027082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04AtanDown ^ 2) 3 q11EdgeS004G027082P04AtanP3 q11EdgeS004G027082P04AtanP4 q11EdgeS004G027082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_987cfb9631474388 : q11EdgeS004G027082P04AtanP5 = N3.frac (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanP5_exact : (q11EdgeS004G027082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P04AtanP5 = N3.frac (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_987cfb9631474388
  have hBridge2 : q11EdgeS004G027082P04AtanP4 = N3.frac (31929510914139192867905014082806565040649393839009197692365741448678260546721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b429a4d3273aac59
  have hBridge3 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge10 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31929510914139192867905014082806565040649393839009197692365741448678260546721 : Int) * (13367434555515156169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04AtanP4 * (q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P04AtanP4 * (q11EdgeS004G027082P04AtanDown ^ 2)) = q11EdgeS004G027082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04AtanDown ^ 2) 4 q11EdgeS004G027082P04AtanP4 q11EdgeS004G027082P04AtanP5 q11EdgeS004G027082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2b8f73d22d21923 : q11EdgeS004G027082P04AtanP6 = N3.frac (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanP6_exact : (q11EdgeS004G027082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P04AtanP6 = N3.frac (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f2b8f73d22d21923
  have hBridge2 : q11EdgeS004G027082P04AtanP5 = N3.frac (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_987cfb9631474388
  have hBridge3 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3656150237 : Int) * (-3656150237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13367434555515156169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P04AtanDown ^ 2) = (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanDown) := pow_two q11EdgeS004G027082P04AtanDown
  have hBridge10 : (q11EdgeS004G027082P04AtanDown ^ 2) = N3.frac (13367434555515156169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426815647534362569342814670238852179016021365657765927198032252978220315021077090160987635871849 : Int) * (13367434555515156169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P04AtanP5 * (q11EdgeS004G027082P04AtanDown ^ 2)) = N3.frac (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P04AtanP5 * (q11EdgeS004G027082P04AtanDown ^ 2)) = q11EdgeS004G027082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P04AtanDown ^ 2) 5 q11EdgeS004G027082P04AtanP5 q11EdgeS004G027082P04AtanP6 q11EdgeS004G027082P04AtanP5_exact hBridge19
def q11EdgeS004G027082P04AtanSeries : QI := ⟨((-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053 : Rat) / (45045 * 2 ^ 494)), ((-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G027082P04AtanShifted : QI := ⟨((138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331 : Rat) / (4295825958251953125 * 2 ^ 494)), ((138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G027082P04AtanPositive : QI := ⟨((206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331 : Rat) / (4295825958251953125 * 2 ^ 494)), ((206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G027082P04AtanValue : QI := ⟨((1034195613167 : Rat) / 1099511627776), ((1034195613169 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_505e6c48cf5dc2fb : q11EdgeS004G027082P04AtanSeries.lo = N3.frac (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6920e01f21bf82c2 : q11EdgeS004G027082P04AtanSeries.hi = N3.frac (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanSeries_exact : atser q11EdgeS004G027082P04AtanRatio = q11EdgeS004G027082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P04AtanRatio q11EdgeS004G027082P04AtanDown q11EdgeS004G027082P04AtanUp q11EdgeS004G027082P04AtanH0 q11EdgeS004G027082P04AtanP6 q11EdgeS004G027082P04AtanSeries
    q11EdgeS004G027082P04AtanDown_exact q11EdgeS004G027082P04AtanUp_exact q11EdgeS004G027082P04AtanH0_exact q11EdgeS004G027082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P04AtanDown = N3.frac (-3656150237) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G027082P04AtanUp = N3.frac (-14624600947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P04AtanH0 = N3.frac (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bf5157a7ffa2e0f7
  have hBridge7 : q11EdgeS004G027082P04AtanP6 = N3.frac (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f2b8f73d22d21923
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3656150237 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3656150236 rfl
  have hBridge11 : q11EdgeS004G027082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3656150237 : Int) * (8532493810930098941585101143912159935300452099634949522084156729024478491084781011437408090877820737820660566690344653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-31196079269033114435709816702983414654630652610287468308651026358767991813981024482059979302128661828626522994401457908677632761 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanH0) = N3.frac (-31196079269033114435709816702983414654630652610287468308651026358767991813981024482059979302128661828626522994401457908677632761) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G027082P04AtanDown) = N3.frac (3656150237) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3656150237) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3656150237 : Int) * (5705430235685415473184780980991403974513055305411106315682993526619635101198430266261067864702113858094303705786481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (20859910108388197639728004128444814136378649114472923738516573599219844684100159802018376377403717516672472862261220779545997 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G027082P04AtanDown) * q11EdgeS004G027082P04AtanP6) = N3.frac (20859910108388197639728004128444814136378649114472923738516573599219844684100159802018376377403717516672472862261220779545997) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20859910108388197639728004128444814136378649114472923738516573599219844684100159802018376377403717516672472862261220779545997 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (20859910108388197639728004128444814136378649114472923738516573599219844684100159802018376377403717516672472862261220779545997 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G027082P04AtanDown) * q11EdgeS004G027082P04AtanP6) / (13 : Rat)) = N3.frac (20859910108388197639728004128444814136378649114472923738516573599219844684100159802018376377403717516672472862261220779545997) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-31196079269033114435709816702983414654630652610287468308651026358767991813981024482059979302128661828626522994401457908677632761 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (20859910108388197639728004128444814136378649114472923738516573599219844684100159802018376377403717516672472862261220779545997 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanH0) - (((-q11EdgeS004G027082P04AtanDown) * q11EdgeS004G027082P04AtanP6) / (13 : Rat))) = N3.frac (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-31196079269033114435709816702983414654630652610287468308651026358767991813981024482059979302128661828626522994401457908677632761 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (20859910108388197639728004128444814136378649114472923738516573599219844684100159802018376377403717516672472862261220779545997 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-30642418380501524725785632155908864290440829911598594274051351852117739490210662744583277466762819669163895374835931329617463712079076872290772016008843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanH0) + (((-q11EdgeS004G027082P04AtanDown) * q11EdgeS004G027082P04AtanP6) / (13 : Rat))) = N3.frac (-30642418380501524725785632155908864290440829911598594274051351852117739490210662744583277466762819669163895374835931329617463712079076872290772016008843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-14624600947 : Int) * 274877906944 - (-3656150237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G027082P04AtanUp - q11EdgeS004G027082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-30642418380501524725785632155908864290440829911598594274051351852117739490210662744583277466762819669163895374835931329617463712079076872290772016008843 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanH0) + (((-q11EdgeS004G027082P04AtanDown) * q11EdgeS004G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P04AtanUp - q11EdgeS004G027082P04AtanDown)) = N3.frac (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G027082P04AtanSeries.lo = N3.frac (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_505e6c48cf5dc2fb
  have hBridge53 : q11EdgeS004G027082P04AtanSeries.hi = N3.frac (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6920e01f21bf82c2
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanH0) - (((-q11EdgeS004G027082P04AtanDown) * q11EdgeS004G027082P04AtanP6) / (13 : Rat))) = q11EdgeS004G027082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G027082P04AtanDown * q11EdgeS004G027082P04AtanH0) + (((-q11EdgeS004G027082P04AtanDown) * q11EdgeS004G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P04AtanUp - q11EdgeS004G027082P04AtanDown)) = q11EdgeS004G027082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc33a51002c8adef : q11EdgeS004G027082P04AtanShifted.lo = N3.frac (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_244e9d9f9f6c9bcb : q11EdgeS004G027082P04AtanShifted.hi = N3.frac (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanShifted_exact : atanS q11EdgeS004G027082P04AtanReduced = q11EdgeS004G027082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P04AtanReduced q11EdgeS004G027082P04AtanRatio q11EdgeS004G027082P04AtanIndex q11EdgeS004G027082P04AtanSeries q11EdgeS004G027082P04AtanShifted
    q11EdgeS004G027082P04AtanIndex_exact q11EdgeS004G027082P04AtanRatio_exact q11EdgeS004G027082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P04AtanSeries.lo = N3.frac (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_505e6c48cf5dc2fb
  have hBridge9 : q11EdgeS004G027082P04AtanSeries.hi = N3.frac (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6920e01f21bf82c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-30642418380501524725785776715085915420650473226667204396613316956156102787572170664438320060286480483271323362184226737379854252316012342550774269768053 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G027082P04AtanSeries.lo) = N3.frac (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-30642418378406135904288312963282029671156659399601168668153096362493437024796781353666924861564210012882200666952120271329191073038048639947671396519563 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G027082P04AtanSeries.hi) = N3.frac (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P04AtanShifted.lo = N3.frac (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc33a51002c8adef
  have hBridge21 : q11EdgeS004G027082P04AtanShifted.hi = N3.frac (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_244e9d9f9f6c9bcb
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G027082P04AtanSeries.lo) = q11EdgeS004G027082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G027082P04AtanSeries.hi) = q11EdgeS004G027082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3240b85fc6c9bc18 : q11EdgeS004G027082P04AtanPositive.lo = N3.frac (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ac9b238524ef024 : q11EdgeS004G027082P04AtanPositive.hi = N3.frac (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P04AtanPositive_exact : atanP q11EdgeS004G027082P04AtanMagnitude = q11EdgeS004G027082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P04AtanMagnitude q11EdgeS004G027082P04AtanReduced q11EdgeS004G027082P04AtanShifted q11EdgeS004G027082P04AtanPositive
    q11EdgeS004G027082P04AtanReduced_exact q11EdgeS004G027082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P04AtanMagnitude = N3.frac (7306769761745141978851) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (7306769761745141978851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1977047726595141978850 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082P04AtanShifted.lo = N3.frac (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc33a51002c8adef
  have hBridge24 : q11EdgeS004G027082P04AtanShifted.hi = N3.frac (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_244e9d9f9f6c9bcb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (138466129380314560277971705368615094081871432871212217591021063111402526402602527643409879212122221837627463946413301186165905967159604797468757313354255246194572363109 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P04AtanShifted.hi) = N3.frac (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (138466129380114728427557298770929085869152546414088125175400597893933757355551008822341384237185268836262963492637664086145699792666298487939797360747975444572409330331 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P04AtanShifted.lo) = N3.frac (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082P04AtanPositive.lo = N3.frac (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3240b85fc6c9bc18
  have hBridge46 : q11EdgeS004G027082P04AtanPositive.hi = N3.frac (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ac9b238524ef024
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P04AtanShifted.hi) = q11EdgeS004G027082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P04AtanShifted.lo) = q11EdgeS004G027082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082P04AtanValue_exact : atanI q11EdgeS004G027082P04AtanArgument = q11EdgeS004G027082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P04AtanArgument q11EdgeS004G027082P04AtanMagnitude q11EdgeS004G027082P04AtanPositive q11EdgeS004G027082P04AtanValue
    q11EdgeS004G027082P04AtanMagnitude_exact q11EdgeS004G027082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P04AtanArgument = N3.frac (7306769761745141978851) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (7306769761745141978851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7306769761745141978851 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P04AtanPositive.lo = N3.frac (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3240b85fc6c9bc18
  have hBridge10 : q11EdgeS004G027082P04AtanPositive.hi = N3.frac (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ac9b238524ef024
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1034195613167 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191670073426459419902043719272159176641318646984125566492071645975207888014972707056681548867255275849673298667566440712614026837804995285489762391275036313280741113856 rfl
  have hInt13 : (206665222842552704022210288888736639020471542476007585710786911564977290638924231811326322963791340810172338267461949248862009502542461615205189484174830392082435570331 : Int) * 1099511627776 < ((1034195613167 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28047369462577877070743854502892661237502608228911348336757612222174721321177827878192183027268155151724207758001936362894495137934912232669364136724963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P04AtanPositive.lo) = N3.frac (1034195613167) 1099511627776 := root129_rdn_cert (1034195613167 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1034195613169 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191670074875965877720641563103978566021494552921218358717887192543560721429837287074539181616703343402073514977266047149387145589837832372305420671044085240030480564223 rfl
  have hInt17 : (206665222842752535873723282700867833718054366802006937315801483058511244260119896923381730985409046486211207380710203503889203209163609810111692046659809731295394235749 : Int) * 1099511627776 ≤ (1034195613169 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28047368013071419252146010671073271857326702291818556110942065653821887906313247860334550277820087599323991448302329926121376385902075145853705856955914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G027082P04AtanPositive.hi) = N3.frac (1034195613169) 1099511627776 := root129_rup_cert (1034195613169 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P04AtanValue.lo = N3.frac (1034195613167) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G027082P04AtanValue.hi = N3.frac (1034195613169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1034195613167 : Int) * 1099511627776 = (1034195613167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P04AtanPositive.lo) = q11EdgeS004G027082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1034195613169 : Int) * 1099511627776 = (1034195613169 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P04AtanPositive.hi) = q11EdgeS004G027082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P04 : EV := ⟨⟨((109141358563 : Rat) / 1099511627776), ((109141358567 : Rat) / 1099511627776)⟩, ⟨((872026402989 : Rat) / 2199023255552), ((872026402991 : Rat) / 2199023255552)⟩, ⟨((1034195613167 : Rat) / 1099511627776), ((1034195613169 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G027082P04AtU_exact : edge q11EdgeS004G027082P04U q11EdgeS004G027082Y = q11EdgeS004G027082P04 := by
  refine q11Edge082_exact q11EdgeS004G027082P04U q11EdgeS004G027082Y q11EdgeS004G027082P04LogArgument q11EdgeS004G027082P04AtanArgument q11EdgeS004G027082P04LogValue q11EdgeS004G027082P04AtanValue q11EdgeS004G027082P04
    q11EdgeS004G027082P04LogArgument_exact q11EdgeS004G027082P04AtanArgument_exact q11EdgeS004G027082P04LogValue_exact q11EdgeS004G027082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P04U = N3.frac (7306769761745141978851) (6083348409525503245000) := rfl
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
  have hInt17 : 0 < (6083348409525503245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6083348409525503244999 rfl
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (7306769761745141978851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7306769761745141978851 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P04LogValue.lo = N3.frac (872026402989) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G027082P04LogValue.hi = N3.frac (872026402991) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (872026402989 : Int) * (2199023255552 : Int) = (872026402989 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.lo) = N3.frac (872026402989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (872026402991 : Int) * (2199023255552 : Int) = (872026402991 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.hi) = N3.frac (872026402991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P04AtanValue.lo = N3.frac (1034195613167) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G027082P04AtanValue.hi = N3.frac (1034195613169) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((872026402989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1326996852563 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1326996852563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7306769761745141978851 : Int) * (-1326996852563 : Int) * (13377424624171853473391040266240000 : Int) = (-9696060476238304808090842511145113 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9696060476238304808090842511145113) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (1034195613167 : Int) * (10451112987634260526086750208 : Int) = (8612461168986914651281328125 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.lo) = N3.frac (8612461168986914651281328125) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9696060476238304808090842511145113 : Int) * 10451112987634260526086750208 + (8612461168986914651281328125 : Int) * 13377424624171853473391040266240000) * (13377424624171853473391040266240000 : Int) = (1327889820064945945549257488854887 : Int) * 13377424624171853473391040266240000 * 10451112987634260526086750208 := rfl
  have hBridge57 : ((q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.lo)) = N3.frac (1327889820064945945549257488854887) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((872026402991 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1326996852561 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1326996852561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7306769761745141978851 : Int) * (-1326996852561 : Int) * (13377424624171853473391040266240000 : Int) = (-9696060476223691268567352227187411 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9696060476223691268567352227187411) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (1034195613169 : Int) * (10451112987634260526086750208 : Int) = (8612461169003570032641171875 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.hi) = N3.frac (8612461169003570032641171875) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9696060476223691268567352227187411 : Int) * 10451112987634260526086750208 + (8612461169003570032641171875 : Int) * 13377424624171853473391040266240000) * (13377424624171853473391040266240000 : Int) = (1327889820100878373213347772812589 : Int) * 13377424624171853473391040266240000 * 10451112987634260526086750208 := rfl
  have hBridge77 : ((q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.hi)) = N3.frac (1327889820100878373213347772812589) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (109141358563 : Int) * 13377424624171853473391040266240000 ≤ (1327889820064945945549257488854887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10542685756647058749724159809421312 rfl
  have hInt80 : (1327889820064945945549257488854887 : Int) * 1099511627776 < ((109141358563 : Int)+1) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2834738867524794723666880456818687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.lo))) = N3.frac (109141358563) 1099511627776 := root129_rdn_cert (109141358563 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((109141358567 : Int)-1) * 13377424624171853473391040266240000 < (1327889820100878373213347772812589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9918533915018779786110024563032063 rfl
  have hInt84 : (1327889820100878373213347772812589 : Int) * 1099511627776 ≤ (109141358567 : Int) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3458890709153073687281015703207936 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.hi))) = N3.frac (109141358567) 1099511627776 := root129_rup_cert (109141358567 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P04.g.lo = N3.frac (109141358563) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (109141358563 : Int) * 1099511627776 = (109141358563 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.lo))) = q11EdgeS004G027082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P04.g.hi = N3.frac (109141358567) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (109141358567 : Int) * 1099511627776 = (109141358567 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P04AtanValue.hi))) = q11EdgeS004G027082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P04.l.lo = N3.frac (872026402989) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872026402989 : Int) * 2199023255552 = (872026402989 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.lo) = q11EdgeS004G027082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P04.l.hi = N3.frac (872026402991) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (872026402991 : Int) * 2199023255552 = (872026402991 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P04LogValue.hi) = q11EdgeS004G027082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P04.a.lo = N3.frac (1034195613167) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1034195613167 : Int) * 1099511627776 = (1034195613167 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G027082P04AtanValue.lo = q11EdgeS004G027082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P04.a.hi = N3.frac (1034195613169) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1034195613169 : Int) * 1099511627776 = (1034195613169 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G027082P04AtanValue.hi = q11EdgeS004G027082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P04_exact : edge (q11EdgeS004G027082X - pinnedEdge 4) q11EdgeS004G027082Y = q11EdgeS004G027082P04 := by
  rw [q11EdgeS004G027082P04U_exact]
  exact q11EdgeS004G027082P04AtU_exact

end Li2Lean.P0.Q11Data
end
