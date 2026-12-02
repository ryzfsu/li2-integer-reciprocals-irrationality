/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082P07U : Rat := ((787814325772094875123 : Rat) / 635242059463539150625)
def q11EdgeS003G017082P07LogArgument : Rat := ((654220401912206468728453132641200964265129 : Rat) / 403532474111478610155140817912146437890625)
def q11EdgeS003G017082P07AtanArgument : Rat := ((787814325772094875123 : Rat) / 183218421618750000000)
theorem q11EdgeS003G017082P07U_exact : q11EdgeS003G017082X - pinnedEdge 7 = q11EdgeS003G017082P07U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (36 : Int) * 5081936475708313205000) * (635242059463539150625 : Int) = (787814325772094875123 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 7) = N3.frac (787814325772094875123) (635242059463539150625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P07U = N3.frac (787814325772094875123) (635242059463539150625) := rfl
  have hInt9 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (787814325772094875123 : Int) * 635242059463539150625 = (787814325772094875123 : Int) * 635242059463539150625 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 7) = q11EdgeS003G017082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P07LogArgument_exact : q11EdgeS003G017082P07U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P07LogArgument := by
  have hBridge1 : q11EdgeS003G017082P07U = N3.frac (787814325772094875123) (635242059463539150625) := rfl
  have hInt2 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (787814325772094875123 : Int) * (787814325772094875123 : Int) * (403532474111478610155140817912146437890625 : Int) = (620651411891740431358101570141200964265129 : Int) * 635242059463539150625 * 635242059463539150625 := rfl
  have hBridge6 : (q11EdgeS003G017082P07U * q11EdgeS003G017082P07U) = N3.frac (620651411891740431358101570141200964265129) (403532474111478610155140817912146437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07U ^ 2) = (q11EdgeS003G017082P07U * q11EdgeS003G017082P07U) := pow_two q11EdgeS003G017082P07U
  have hBridge8 : (q11EdgeS003G017082P07U ^ 2) = N3.frac (620651411891740431358101570141200964265129) (403532474111478610155140817912146437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((620651411891740431358101570141200964265129 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 403532474111478610155140817912146437890625) * (403532474111478610155140817912146437890625 : Int) = (654220401912206468728453132641200964265129 : Int) * 403532474111478610155140817912146437890625 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P07U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (654220401912206468728453132641200964265129) (403532474111478610155140817912146437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P07LogArgument = N3.frac (654220401912206468728453132641200964265129) (403532474111478610155140817912146437890625) := rfl
  have hInt23 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (654220401912206468728453132641200964265129 : Int) * 403532474111478610155140817912146437890625 = (654220401912206468728453132641200964265129 : Int) * 403532474111478610155140817912146437890625 := rfl
  have hBridge26 : ((q11EdgeS003G017082P07U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P07AtanArgument_exact : q11EdgeS003G017082P07U / q11EdgeS003G017082Y = q11EdgeS003G017082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P07U = N3.frac (787814325772094875123) (635242059463539150625) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183218421618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (787814325772094875123 : Int) * 1016387295141662641 * (183218421618750000000 : Int) = (787814325772094875123 : Int) * 635242059463539150625 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P07U / q11EdgeS003G017082Y) = N3.frac (787814325772094875123) (183218421618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P07AtanArgument = N3.frac (787814325772094875123) (183218421618750000000) := rfl
  have hInt10 : (183218421618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183218421618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787814325772094875123 : Int) * 183218421618750000000 = (787814325772094875123 : Int) * 183218421618750000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P07U / q11EdgeS003G017082Y) = q11EdgeS003G017082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P07LogK : Int := 1
def q11EdgeS003G017082P07LogDown : Rat := ((445641296041 : Rat) / 549755813888)
def q11EdgeS003G017082P07LogUp : Rat := ((891282592083 : Rat) / 1099511627776)
def q11EdgeS003G017082P07LogY : Rat := ((-104114517847 : Rat) / 995397109929)
theorem q11EdgeS003G017082P07LogK_exact : logRed q11EdgeS003G017082P07LogArgument = q11EdgeS003G017082P07LogK := by
  have hBridge1 : q11EdgeS003G017082P07LogArgument = N3.frac (654220401912206468728453132641200964265129) (403532474111478610155140817912146437890625) := rfl
  have hInt2 : (403532474111478610155140817912146437890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (92216700198271030422036446722232430679719 : Int) * 654220401912206468728453132641200964265129 + (-149504811972242250879843490360515292497086 : Int) * 403532474111478610155140817912146437890625 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P07LogArgument.num = (654220401912206468728453132641200964265129 : Int) ∧ q11EdgeS003G017082P07LogArgument.den = (403532474111478610155140817912146437890625 : Nat) := N3.canonical hInt2 (92216700198271030422036446722232430679719) (-149504811972242250879843490360515292497086) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 654220401912206468728453132641200964265129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (654220401912206468728453132641200964265129 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 654220401912206468728453132641200964265129 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 403532474111478610155140817912146437890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (403532474111478610155140817912146437890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 403532474111478610155140817912146437890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654220401912206468728453132641200964265129 : Int) * 1 * (403532474111478610155140817912146437890625 : Int) = (654220401912206468728453132641200964265129 : Int) * 403532474111478610155140817912146437890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P07LogArgument / pow2z (0 : Int)) = N3.frac (654220401912206468728453132641200964265129) (403532474111478610155140817912146437890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (403532474111478610155140817912146437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403532474111478610155140817912146437890624 rfl
  have hInt41 : (4 : Int) * 403532474111478610155140817912146437890625 < (654220401912206468728453132641200964265129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348531309290704965564796126275017141232886 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G017082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 654220401912206468728453132641200964265129 : Int) - (Nat.log2 403532474111478610155140817912146437890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G017082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G017082P07LogDown_exact : rdn (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK) = q11EdgeS003G017082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogArgument = N3.frac (654220401912206468728453132641200964265129) (403532474111478610155140817912146437890625) := rfl
  have hInt10 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (807064948222957220310281635824292875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (654220401912206468728453132641200964265129 : Int) * 1 * (807064948222957220310281635824292875781250 : Int) = (654220401912206468728453132641200964265129 : Int) * 403532474111478610155140817912146437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK) = N3.frac (654220401912206468728453132641200964265129) (807064948222957220310281635824292875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (807064948222957220310281635824292875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (891282592082 : Int) * 807064948222957220310281635824292875781250 ≤ (654220401912206468728453132641200964265129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76646497872992103934405351654253610560604 rfl
  have hInt18 : (654220401912206468728453132641200964265129 : Int) * 1099511627776 < ((891282592082 : Int)+1) * 807064948222957220310281635824292875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730418450349965116375876284170039265220645 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK)) = N3.frac (891282592082) 1099511627776 := root129_rdn_cert (891282592082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P07LogDown = N3.frac (445641296041) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (891282592082 : Int) * 549755813888 = (445641296041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK)) = q11EdgeS003G017082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P07LogUp_exact : rup (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK) = q11EdgeS003G017082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogArgument = N3.frac (654220401912206468728453132641200964265129) (403532474111478610155140817912146437890625) := rfl
  have hInt10 : (403532474111478610155140817912146437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (807064948222957220310281635824292875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (654220401912206468728453132641200964265129 : Int) * 1 * (807064948222957220310281635824292875781250 : Int) = (654220401912206468728453132641200964265129 : Int) * 403532474111478610155140817912146437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK) = N3.frac (654220401912206468728453132641200964265129) (807064948222957220310281635824292875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (807064948222957220310281635824292875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((891282592083 : Int)-1) * 807064948222957220310281635824292875781250 < (654220401912206468728453132641200964265129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76646497872992103934405351654253610560603 rfl
  have hInt18 : (654220401912206468728453132641200964265129 : Int) * 1099511627776 ≤ (891282592083 : Int) * 807064948222957220310281635824292875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730418450349965116375876284170039265220646 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK)) = N3.frac (891282592083) 1099511627776 := root129_rup_cert (891282592083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P07LogUp = N3.frac (891282592083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (891282592083 : Int) * 1099511627776 = (891282592083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P07LogArgument / pow2z q11EdgeS003G017082P07LogK)) = q11EdgeS003G017082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P07LogY_exact : logCoordinate q11EdgeS003G017082P07LogDown = q11EdgeS003G017082P07LogY := by
  have hBridge1 : q11EdgeS003G017082P07LogDown = N3.frac (445641296041) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((445641296041 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-104114517847 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P07LogDown - (1 : Rat)) = N3.frac (-104114517847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((445641296041 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (995397109929 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P07LogDown + (1 : Rat)) = N3.frac (995397109929) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-104114517847 : Int) * 549755813888 * (995397109929 : Int) = (-104114517847 : Int) * 549755813888 * (995397109929 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P07LogDown - (1 : Rat)) / (q11EdgeS003G017082P07LogDown + (1 : Rat))) = N3.frac (-104114517847) (995397109929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P07LogDown = ((q11EdgeS003G017082P07LogDown - (1 : Rat)) / (q11EdgeS003G017082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P07LogDown = N3.frac (-104114517847) (995397109929) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt23 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-104114517847 : Int) * 995397109929 = (-104114517847 : Int) * 995397109929 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P07LogDown = q11EdgeS003G017082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P07LogH0 : Rat := ((368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692 : Rat) / 367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385)
def q11EdgeS003G017082P07LogH1 : Rat := ((124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123 : Rat) / 371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985)
def q11EdgeS003G017082P07LogH2 : Rat := ((75488100088671645478899398843596217536096606165150287491316357502452778592 : Rat) / 374488928220421241518850016318821733921011570898676160945123760346450209585)
def q11EdgeS003G017082P07LogH3 : Rat := ((10891578385665501329465689086542587727934337121815 : Rat) / 75592068064482059208732138599404161163368696019437)
def q11EdgeS003G017082P07LogH4 : Rat := ((1221836440715964705319348 : Rat) / 10898969471005062814235451)
def q11EdgeS003G017082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P07LogP1 : Rat := ((10839832826513281515409 : Rat) / 990815406455005710385041)
def q11EdgeS003G017082P07LogP2 : Rat := ((117501975706754917915682463945728559504437281 : Rat) / 981715169668598171541975825966287807316476571681)
def q11EdgeS003G017082P07LogP3 : Rat := ((1273701773446248101313664940936994820582404091796994303651475562929 : Rat) / 972698514858236990958051990438498010184445638697860158299022754146623921)
def q11EdgeS003G017082P07LogP4 : Rat := ((13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961 : Rat) / 963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761)
def q11EdgeS003G017082P07LogP5 : Rat := ((149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049 : Rat) / 954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201)
def q11EdgeS003G017082P07LogP6 : Rat := ((1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041 : Rat) / 946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241)
theorem q11EdgeS003G017082P07LogH6_exact : hsum (q11EdgeS003G017082P07LogY ^ 2) 6 0 = q11EdgeS003G017082P07LogH6 := by
  have hBridge1 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt2 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge6 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge8 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P07LogH5_exact : hsum (q11EdgeS003G017082P07LogY ^ 2) 5 1 = q11EdgeS003G017082P07LogH5 := by
  have hBridge1 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt2 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge6 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge8 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10839832826513281515409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 990815406455005710385041 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH6)) = q11EdgeS003G017082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 5 0 q11EdgeS003G017082P07LogH6 q11EdgeS003G017082P07LogH5 q11EdgeS003G017082P07LogH6_exact hBridge32
theorem q11EdgeS003G017082P07LogH4_exact : hsum (q11EdgeS003G017082P07LogY ^ 2) 4 2 = q11EdgeS003G017082P07LogH4 := by
  have hBridge1 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt2 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge6 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge8 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogH4 = N3.frac (1221836440715964705319348) (10898969471005062814235451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10898969471005062814235451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10839832826513281515409 : Int) * (1 : Int) * (10898969471005062814235451 : Int) = (10839832826513281515409 : Int) * 990815406455005710385041 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH5) = N3.frac (10839832826513281515409) (10898969471005062814235451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10898969471005062814235451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10898969471005062814235451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10898969471005062814235451 + (10839832826513281515409 : Int) * 9) * (10898969471005062814235451 : Int) = (1221836440715964705319348 : Int) * 9 * 10898969471005062814235451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH5)) = N3.frac (1221836440715964705319348) (10898969471005062814235451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10898969471005062814235451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10898969471005062814235451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1221836440715964705319348 : Int) * 10898969471005062814235451 = (1221836440715964705319348 : Int) * 10898969471005062814235451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH5)) = q11EdgeS003G017082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 4 1 q11EdgeS003G017082P07LogH5 q11EdgeS003G017082P07LogH4 q11EdgeS003G017082P07LogH5_exact hBridge32
theorem q11EdgeS003G017082P07LogH3_exact : hsum (q11EdgeS003G017082P07LogY ^ 2) 3 3 = q11EdgeS003G017082P07LogH3 := by
  have hBridge1 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt2 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge6 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge8 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogH3 = N3.frac (10891578385665501329465689086542587727934337121815) (75592068064482059208732138599404161163368696019437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P07LogH4 = N3.frac (1221836440715964705319348) (10898969471005062814235451) := rfl
  have hInt19 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10898969471005062814235451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10798866866354579886961734085629165880481242288491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10839832826513281515409 : Int) * (1221836440715964705319348 : Int) * (10798866866354579886961734085629165880481242288491 : Int) = (13244502758703063214850714416203121064727833332 : Int) * 990815406455005710385041 * 10898969471005062814235451 := rfl
  have hBridge23 : ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH4) = N3.frac (13244502758703063214850714416203121064727833332) (10798866866354579886961734085629165880481242288491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10798866866354579886961734085629165880481242288491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75592068064482059208732138599404161163368696019437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10798866866354579886961734085629165880481242288491 + (13244502758703063214850714416203121064727833332 : Int) * 7) * (75592068064482059208732138599404161163368696019437 : Int) = (10891578385665501329465689086542587727934337121815 : Int) * 7 * 10798866866354579886961734085629165880481242288491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH4)) = N3.frac (10891578385665501329465689086542587727934337121815) (75592068064482059208732138599404161163368696019437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75592068064482059208732138599404161163368696019437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75592068064482059208732138599404161163368696019437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10891578385665501329465689086542587727934337121815 : Int) * 75592068064482059208732138599404161163368696019437 = (10891578385665501329465689086542587727934337121815 : Int) * 75592068064482059208732138599404161163368696019437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH4)) = q11EdgeS003G017082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 3 2 q11EdgeS003G017082P07LogH4 q11EdgeS003G017082P07LogH3 q11EdgeS003G017082P07LogH4_exact hBridge32
theorem q11EdgeS003G017082P07LogH2_exact : hsum (q11EdgeS003G017082P07LogY ^ 2) 2 4 = q11EdgeS003G017082P07LogH2 := by
  have hBridge1 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt2 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge6 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge8 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogH2 = N3.frac (75488100088671645478899398843596217536096606165150287491316357502452778592) (374488928220421241518850016318821733921011570898676160945123760346450209585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P07LogH3 = N3.frac (10891578385665501329465689086542587727934337121815) (75592068064482059208732138599404161163368696019437) := rfl
  have hInt19 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75592068064482059208732138599404161163368696019437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74897785644084248303770003263764346784202314179735232189024752069290041917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10839832826513281515409 : Int) * (10891578385665501329465689086542587727934337121815 : Int) * (74897785644084248303770003263764346784202314179735232189024752069290041917 : Int) = (118062888917479435025879115966374150378858397083011060458321086632547335 : Int) * 990815406455005710385041 * 75592068064482059208732138599404161163368696019437 := rfl
  have hBridge23 : ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH3) = N3.frac (118062888917479435025879115966374150378858397083011060458321086632547335) (74897785644084248303770003263764346784202314179735232189024752069290041917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74897785644084248303770003263764346784202314179735232189024752069290041917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (374488928220421241518850016318821733921011570898676160945123760346450209585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74897785644084248303770003263764346784202314179735232189024752069290041917 + (118062888917479435025879115966374150378858397083011060458321086632547335 : Int) * 5) * (374488928220421241518850016318821733921011570898676160945123760346450209585 : Int) = (75488100088671645478899398843596217536096606165150287491316357502452778592 : Int) * 5 * 74897785644084248303770003263764346784202314179735232189024752069290041917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH3)) = N3.frac (75488100088671645478899398843596217536096606165150287491316357502452778592) (374488928220421241518850016318821733921011570898676160945123760346450209585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374488928220421241518850016318821733921011570898676160945123760346450209585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (374488928220421241518850016318821733921011570898676160945123760346450209585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75488100088671645478899398843596217536096606165150287491316357502452778592 : Int) * 374488928220421241518850016318821733921011570898676160945123760346450209585 = (75488100088671645478899398843596217536096606165150287491316357502452778592 : Int) * 374488928220421241518850016318821733921011570898676160945123760346450209585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH3)) = q11EdgeS003G017082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 2 3 q11EdgeS003G017082P07LogH3 q11EdgeS003G017082P07LogH2 q11EdgeS003G017082P07LogH3_exact hBridge32
theorem q11EdgeS003G017082P07LogH1_exact : hsum (q11EdgeS003G017082P07LogY ^ 2) 1 5 = q11EdgeS003G017082P07LogH1 := by
  have hBridge1 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt2 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge6 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge8 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogH1 = N3.frac (124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123) (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P07LogH2 = N3.frac (75488100088671645478899398843596217536096606165150287491316357502452778592) (374488928220421241518850016318821733921011570898676160945123760346450209585) := rfl
  have hInt19 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (374488928220421241518850016318821733921011570898676160945123760346450209585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10839832826513281515409 : Int) * (75488100088671645478899398843596217536096606165150287491316357502452778592 : Int) * (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) = (818278385352303059806467843401699805709117000128418149742778433693613881803560629622164513324128 : Int) * 990815406455005710385041 * 374488928220421241518850016318821733921011570898676160945123760346450209585 := rfl
  have hBridge23 : ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH2) = N3.frac (818278385352303059806467843401699805709117000128418149742778433693613881803560629622164513324128) (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 + (818278385352303059806467843401699805709117000128418149742778433693613881803560629622164513324128 : Int) * 3) * (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) = (124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123 : Int) * 3 * 371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH2)) = N3.frac (124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123) (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123 : Int) * 371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 = (124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123 : Int) * 371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH2)) = q11EdgeS003G017082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 1 4 q11EdgeS003G017082P07LogH2 q11EdgeS003G017082P07LogH1 q11EdgeS003G017082P07LogH2_exact hBridge32
theorem q11EdgeS003G017082P07LogH0_exact : hsum (q11EdgeS003G017082P07LogY ^ 2) 0 6 = q11EdgeS003G017082P07LogH0 := by
  have hBridge1 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt2 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge6 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge8 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P07LogH0 = N3.frac (368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692) (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P07LogH1 = N3.frac (124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123) (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985) := rfl
  have hInt19 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10839832826513281515409 : Int) * (124501411594557679967402744669843375489338333696877084234746726190101027338311789932765253012930123 : Int) * (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) = (1349574488349927615474869090705392476413936587781397538217622651398307175110312192263021535822176369027953674604864765307 : Int) * 990815406455005710385041 * 371049399627616130722788830479325027050887650090245998255011843269222240369524687909429265498817985 := rfl
  have hBridge23 : ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH1) = N3.frac (1349574488349927615474869090705392476413936587781397538217622651398307175110312192263021535822176369027953674604864765307) (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 + (1349574488349927615474869090705392476413936587781397538217622651398307175110312192263021535822176369027953674604864765307 : Int) * 1) * (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) = (368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692 : Int) * 1 * 367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH1)) = N3.frac (368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692) (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692 : Int) * 367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 = (368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692 : Int) * 367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P07LogY ^ 2) * q11EdgeS003G017082P07LogH1)) = q11EdgeS003G017082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 0 5 q11EdgeS003G017082P07LogH1 q11EdgeS003G017082P07LogH0 q11EdgeS003G017082P07LogH1_exact hBridge32
theorem q11EdgeS003G017082P07LogP0_exact : (q11EdgeS003G017082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P07LogP0 := by
  have hBridge1 : q11EdgeS003G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P07LogP1_exact : (q11EdgeS003G017082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P07LogP1 := by
  have hBridge1 : q11EdgeS003G017082P07LogP1 = N3.frac (10839832826513281515409) (990815406455005710385041) := rfl
  have hBridge2 : q11EdgeS003G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt4 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge8 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge10 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10839832826513281515409 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 1 * 990815406455005710385041 := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogP0 * (q11EdgeS003G017082P07LogY ^ 2)) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10839832826513281515409 : Int) * 990815406455005710385041 = (10839832826513281515409 : Int) * 990815406455005710385041 := rfl
  have hBridge19 : (q11EdgeS003G017082P07LogP0 * (q11EdgeS003G017082P07LogY ^ 2)) = q11EdgeS003G017082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 0 q11EdgeS003G017082P07LogP0 q11EdgeS003G017082P07LogP1 q11EdgeS003G017082P07LogP0_exact hBridge19
theorem q11EdgeS003G017082P07LogP2_exact : (q11EdgeS003G017082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P07LogP2 := by
  have hBridge1 : q11EdgeS003G017082P07LogP2 = N3.frac (117501975706754917915682463945728559504437281) (981715169668598171541975825966287807316476571681) := rfl
  have hBridge2 : q11EdgeS003G017082P07LogP1 = N3.frac (10839832826513281515409) (990815406455005710385041) := rfl
  have hBridge3 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt4 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge8 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge10 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge9.trans hBridge8
  have hInt11 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (981715169668598171541975825966287807316476571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10839832826513281515409 : Int) * (10839832826513281515409 : Int) * (981715169668598171541975825966287807316476571681 : Int) = (117501975706754917915682463945728559504437281 : Int) * 990815406455005710385041 * 990815406455005710385041 := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogP1 * (q11EdgeS003G017082P07LogY ^ 2)) = N3.frac (117501975706754917915682463945728559504437281) (981715169668598171541975825966287807316476571681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (981715169668598171541975825966287807316476571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (981715169668598171541975825966287807316476571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117501975706754917915682463945728559504437281 : Int) * 981715169668598171541975825966287807316476571681 = (117501975706754917915682463945728559504437281 : Int) * 981715169668598171541975825966287807316476571681 := rfl
  have hBridge19 : (q11EdgeS003G017082P07LogP1 * (q11EdgeS003G017082P07LogY ^ 2)) = q11EdgeS003G017082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 1 q11EdgeS003G017082P07LogP1 q11EdgeS003G017082P07LogP2 q11EdgeS003G017082P07LogP1_exact hBridge19
theorem q11EdgeS003G017082P07LogP3_exact : (q11EdgeS003G017082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P07LogP3 := by
  have hBridge1 : q11EdgeS003G017082P07LogP3 = N3.frac (1273701773446248101313664940936994820582404091796994303651475562929) (972698514858236990958051990438498010184445638697860158299022754146623921) := rfl
  have hBridge2 : q11EdgeS003G017082P07LogP2 = N3.frac (117501975706754917915682463945728559504437281) (981715169668598171541975825966287807316476571681) := rfl
  have hBridge3 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt4 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge8 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge10 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge9.trans hBridge8
  have hInt11 : (981715169668598171541975825966287807316476571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (972698514858236990958051990438498010184445638697860158299022754146623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117501975706754917915682463945728559504437281 : Int) * (10839832826513281515409 : Int) * (972698514858236990958051990438498010184445638697860158299022754146623921 : Int) = (1273701773446248101313664940936994820582404091796994303651475562929 : Int) * 981715169668598171541975825966287807316476571681 * 990815406455005710385041 := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogP2 * (q11EdgeS003G017082P07LogY ^ 2)) = N3.frac (1273701773446248101313664940936994820582404091796994303651475562929) (972698514858236990958051990438498010184445638697860158299022754146623921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972698514858236990958051990438498010184445638697860158299022754146623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972698514858236990958051990438498010184445638697860158299022754146623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1273701773446248101313664940936994820582404091796994303651475562929 : Int) * 972698514858236990958051990438498010184445638697860158299022754146623921 = (1273701773446248101313664940936994820582404091796994303651475562929 : Int) * 972698514858236990958051990438498010184445638697860158299022754146623921 := rfl
  have hBridge19 : (q11EdgeS003G017082P07LogP2 * (q11EdgeS003G017082P07LogY ^ 2)) = q11EdgeS003G017082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 2 q11EdgeS003G017082P07LogP2 q11EdgeS003G017082P07LogP3 q11EdgeS003G017082P07LogP2_exact hBridge19
theorem q11EdgeS003G017082P07LogP4_exact : (q11EdgeS003G017082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P07LogP4 := by
  have hBridge1 : q11EdgeS003G017082P07LogP4 = N3.frac (13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961) (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761) := rfl
  have hBridge2 : q11EdgeS003G017082P07LogP3 = N3.frac (1273701773446248101313664940936994820582404091796994303651475562929) (972698514858236990958051990438498010184445638697860158299022754146623921) := rfl
  have hBridge3 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt4 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge8 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge10 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge9.trans hBridge8
  have hInt11 : (972698514858236990958051990438498010184445638697860158299022754146623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1273701773446248101313664940936994820582404091796994303651475562929 : Int) * (10839832826513281515409 : Int) * (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 : Int) = (13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961 : Int) * 972698514858236990958051990438498010184445638697860158299022754146623921 * 990815406455005710385041 := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogP3 * (q11EdgeS003G017082P07LogY ^ 2)) = N3.frac (13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961) (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961 : Int) * 963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 = (13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961 : Int) * 963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 := rfl
  have hBridge19 : (q11EdgeS003G017082P07LogP3 * (q11EdgeS003G017082P07LogY ^ 2)) = q11EdgeS003G017082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 3 q11EdgeS003G017082P07LogP3 q11EdgeS003G017082P07LogP4 q11EdgeS003G017082P07LogP3_exact hBridge19
theorem q11EdgeS003G017082P07LogP5_exact : (q11EdgeS003G017082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P07LogP5 := by
  have hBridge1 : q11EdgeS003G017082P07LogP5 = N3.frac (149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049) (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201) := rfl
  have hBridge2 : q11EdgeS003G017082P07LogP4 = N3.frac (13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961) (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761) := rfl
  have hBridge3 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt4 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge8 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge10 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge9.trans hBridge8
  have hInt11 : (963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13806714294990822891613659970981854558464939494156696617054240052544172986473128462672961 : Int) * (10839832826513281515409 : Int) * (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 : Int) = (149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049 : Int) * 963764674357444495383867092154090979352954935299340255207822969530447377583181007556959131165761 * 990815406455005710385041 := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogP4 * (q11EdgeS003G017082P07LogY ^ 2)) = N3.frac (149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049) (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049 : Int) * 954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 = (149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049 : Int) * 954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 := rfl
  have hBridge19 : (q11EdgeS003G017082P07LogP4 * (q11EdgeS003G017082P07LogY ^ 2)) = q11EdgeS003G017082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 4 q11EdgeS003G017082P07LogP4 q11EdgeS003G017082P07LogP5 q11EdgeS003G017082P07LogP4_exact hBridge19
theorem q11EdgeS003G017082P07LogP6_exact : (q11EdgeS003G017082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P07LogP6 := by
  have hBridge1 : q11EdgeS003G017082P07LogP6 = N3.frac (1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041) (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241) := rfl
  have hBridge2 : q11EdgeS003G017082P07LogP5 = N3.frac (149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049) (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201) := rfl
  have hBridge3 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hInt4 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge8 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge10 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge9.trans hBridge8
  have hInt11 : (954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149662474841131700585417984095006701240476396572273713909623945884159355241512608773006846985995693912849156049 : Int) * (10839832826513281515409 : Int) * (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 : Int) = (1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041 : Int) * 954912887550447587116248139149688023026842826013509492210804226526445806792699728439883876785385891761765312318505781201 * 990815406455005710385041 := rfl
  have hBridge15 : (q11EdgeS003G017082P07LogP5 * (q11EdgeS003G017082P07LogY ^ 2)) = N3.frac (1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041) (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041 : Int) * 946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 = (1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041 : Int) * 946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 := rfl
  have hBridge19 : (q11EdgeS003G017082P07LogP5 * (q11EdgeS003G017082P07LogY ^ 2)) = q11EdgeS003G017082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07LogY ^ 2) 5 q11EdgeS003G017082P07LogP5 q11EdgeS003G017082P07LogP6 q11EdgeS003G017082P07LogP5_exact hBridge19
def q11EdgeS003G017082P07LogPositive : QI := ⟨((265635046681 : Rat) / 549755813888), ((265635046683 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082P07LogPositive_exact : logPos q11EdgeS003G017082P07LogArgument q11EdgeS003G017082P07LogK = q11EdgeS003G017082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P07LogArgument q11EdgeS003G017082P07LogK q11EdgeS003G017082P07LogDown q11EdgeS003G017082P07LogUp q11EdgeS003G017082P07LogY q11EdgeS003G017082P07LogH0 q11EdgeS003G017082P07LogP6 q11EdgeS003G017082P07LogPositive
    q11EdgeS003G017082P07LogDown_exact q11EdgeS003G017082P07LogUp_exact q11EdgeS003G017082P07LogY_exact q11EdgeS003G017082P07LogH0_exact q11EdgeS003G017082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P07LogDown = N3.frac (445641296041) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082P07LogUp = N3.frac (891282592083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P07LogY = N3.frac (-104114517847) (995397109929) := rfl
  have hBridge7 : q11EdgeS003G017082P07LogH0 = N3.frac (368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692) (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385) := rfl
  have hBridge8 : q11EdgeS003G017082P07LogP6 = N3.frac (1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041) (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (445641296041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445641296040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (995397109929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995397109928 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-104114517847 : Int) * 1 < (0 : Int) * 995397109929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104114517846 rfl
  have hBridge16 : q11EdgeS003G017082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082P07LogY) = N3.frac (104114517847) (995397109929) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104114517847) (995397109929))
  have hInt18 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-104114517847 : Int) * (368991036195272248655230402663335281341748424602982552039377249864079942790299707641618314098195744697307598917229590527692 : Int) * (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 : Int) = (-38417323823335695509638807507988817481800232459511360803733348927739529527875397889732152243138652571787287620316618078791890881719124 : Int) * 995397109929 * 367641461706922321039755533572629888865334488015201154501159627212681635615189395449355292562373568328279645242624725762385 := rfl
  have hBridge22 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0) = N3.frac (-38417323823335695509638807507988817481800232459511360803733348927739529527875397889732152243138652571787287620316618078791890881719124) (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38417323823335695509638807507988817481800232459511360803733348927739529527875397889732152243138652571787287620316618078791890881719124 : Int) * (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 : Int) = (-76834647646671391019277615015977634963600464919022721607466697855479059055750795779464304486277305143574575240633236157583781763438248 : Int) * 1 * 365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) = N3.frac (-76834647646671391019277615015977634963600464919022721607466697855479059055750795779464304486277305143574575240633236157583781763438248) (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (941787411344991312879200318071034109250835919644964778557307485551511336646783465874196423575885565323374730778955192899430496697927023604219373887375098889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104114517847 : Int) * (1622316207680117524881334696724832138120457862485048330456186750979026473374679056696943161697945187685655518898682396067657439059041 : Int) * (941787411344991312879200318071034109250835919644964778557307485551511336646783465874196423575885565323374730778955192899430496697927023604219373887375098889 : Int) = (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727 : Int) * 995397109929 * 946142400807419888266027947517269859789488518496922764192663771958500526946312917552457672618830549025113906307944052848711329340895442209414241 := rfl
  have hBridge32 : ((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) = N3.frac (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727) (941787411344991312879200318071034109250835919644964778557307485551511336646783465874196423575885565323374730778955192899430496697927023604219373887375098889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (995397109929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-104114517847 : Int) * (-104114517847 : Int) * (990815406455005710385041 : Int) = (10839832826513281515409 : Int) * 995397109929 * 995397109929 := rfl
  have hBridge37 : (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) = N3.frac (10839832826513281515409) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082P07LogY ^ 2) = (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogY) := pow_two q11EdgeS003G017082P07LogY
  have hBridge39 : (q11EdgeS003G017082P07LogY ^ 2) = N3.frac (10839832826513281515409) (990815406455005710385041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 990815406455005710385041 - (10839832826513281515409 : Int) * 1) * (990815406455005710385041 : Int) = (979975573628492428869632 : Int) * 1 * 990815406455005710385041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2)) = N3.frac (979975573628492428869632) (990815406455005710385041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (941787411344991312879200318071034109250835919644964778557307485551511336646783465874196423575885565323374730778955192899430496697927023604219373887375098889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (990815406455005710385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (931483960237362618394531660333055410468319047661136234901361741860797868785617112204728665224981965489312212596601445526166938487726248833880196227664969728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (979975573628492428869632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727 : Int) * 990815406455005710385041 * (931483960237362618394531660333055410468319047661136234901361741860797868785617112204728665224981965489312212596601445526166938487726248833880196227664969728 : Int) = (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727 : Int) * 941787411344991312879200318071034109250835919644964778557307485551511336646783465874196423575885565323374730778955192899430496697927023604219373887375098889 * (979975573628492428869632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))) = N3.frac (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727) (931483960237362618394531660333055410468319047661136234901361741860797868785617112204728665224981965489312212596601445526166938487726248833880196227664969728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (931483960237362618394531660333055410468319047661136234901361741860797868785617112204728665224981965489312212596601445526166938487726248833880196227664969728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727 : Int) * (465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 : Int) = (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727 : Int) * 1 * 931483960237362618394531660333055410468319047661136234901361741860797868785617112204728665224981965489312212596601445526166938487726248833880196227664969728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2)))) = N3.frac (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727) (465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G017082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G017082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((891282592083 : Int) * 549755813888 - (445641296041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G017082P07LogUp - q11EdgeS003G017082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (891282592082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445641296041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (891282592082 : Int) = (1 : Int) * 1099511627776 * (445641296041 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082P07LogUp - q11EdgeS003G017082P07LogDown) / q11EdgeS003G017082P07LogDown) = N3.frac (1) (891282592082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (179310662345692304040947344614113166515151416674768725218512135308203589741231294099410268055809028356692600924845778263787135658887302900521937773825506672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76834647646671391019277615015977634963600464919022721607466697855479059055750795779464304486277305143574575240633236157583781763438248 : Int) * 465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 - (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727 : Int) * 365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665) * (179310662345692304040947344614113166515151416674768725218512135308203589741231294099410268055809028356692600924845778263787135658887302900521937773825506672640 : Int) = (-37648038951109975206668071639221558927796481702031232645400347502948864904986068435520010349354263863350973883442386141788982649418381561594196721090501062263 : Int) * 365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 * 465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) = N3.frac (-37648038951109975206668071639221558927796481702031232645400347502948864904986068435520010349354263863350973883442386141788982649418381561594196721090501062263) (179310662345692304040947344614113166515151416674768725218512135308203589741231294099410268055809028356692600924845778263787135658887302900521937773825506672640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (179310662345692304040947344614113166515151416674768725218512135308203589741231294099410268055809028356692600924845778263787135658887302900521937773825506672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17100397333688002018065199338351551677241460483052132150508130579777106260417107973042513661938574634236583797916963411692346158875208177616304185278464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37648038951109975206668071639221558927796481702031232645400347502948864904986068435520010349354263863350973883442386141788982649418381561594196721090501062263 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 179310662345692304040947344614113166515151416674768725218512135308203589741231294099410268055809028356692600924845778263787135658887302900521937773825506672640) * (17100397333688002018065199338351551677241460483052132150508130579777106260417107973042513661938574634236583797916963411692346158875208177616304185278464000000000000000000000 : Int) = (8262695417227076987833316136534030052261855652663210870796727178679019234804798365909647040713449064671271703904173132350696203779149542279072758058308097601866021421261113 : Int) * 179310662345692304040947344614113166515151416674768725218512135308203589741231294099410268055809028356692600924845778263787135658887302900521937773825506672640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) + ((q11EdgeS003G017082P07LogK : Rat) * L2.lo)) = N3.frac (8262695417227076987833316136534030052261855652663210870796727178679019234804798365909647040713449064671271703904173132350696203779149542279072758058308097601866021421261113) (17100397333688002018065199338351551677241460483052132150508130579777106260417107973042513661938574634236583797916963411692346158875208177616304185278464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76834647646671391019277615015977634963600464919022721607466697855479059055750795779464304486277305143574575240633236157583781763438248 : Int) * 465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 + (168906669757988954511315187839337868092421579159511036171938209136370796484853492966371013678945321066525946148270914110170843058394839081204727 : Int) * 365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665) * (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 : Int) = (-12549346316993305690318140048082615411053397181200022676482508001698824161317020974075557719923386060939395328740387054418271348517850004146410898332657807491 : Int) * 365949248473143601576273368430881123592518406444222116610038502606598321909332200204256962502886918882428566795026046026194220178220665 * 465741980118681309197265830166527705234159523830568117450680870930398934392808556102364332612490982744656106298300722763083469243863124416940098113832484864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) = N3.frac (-12549346316993305690318140048082615411053397181200022676482508001698824161317020974075557719923386060939395328740387054418271348517850004146410898332657807491) (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (891282592082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12549346316993305690318140048082615411053397181200022676482508001698824161317020974075557719923386060939395328740387054418271348517850004146410898332657807491 : Int) * 891282592082 + (1 : Int) * 59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880) * (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 : Int) = (-12549346316926244781339455047417794155929497735342162384815053297101490241146518550762104404634767045518373563527107670378131043316753686919331173633079275651 : Int) * 59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 * 891282592082 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) + ((q11EdgeS003G017082P07LogUp - q11EdgeS003G017082P07LogDown) / q11EdgeS003G017082P07LogDown)) = N3.frac (-12549346316926244781339455047417794155929497735342162384815053297101490241146518550762104404634767045518373563527107670378131043316753686919331173633079275651) (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5700132444562667339355066446117183892413820161017377383502710193259035420139035991014171220646191544745527932638987803897448719625069392538768061759488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12549346316926244781339455047417794155929497735342162384815053297101490241146518550762104404634767045518373563527107670378131043316753686919331173633079275651 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880) * (5700132444562667339355066446117183892413820161017377383502710193259035420139035991014171220646191544745527932638987803897448719625069392538768061759488000000000000000000000 : Int) = (2754231805752888859391914691007516852215264999678568798002746232650263329770145016729438822390958458114073989958670763120298968827954018387737283687198488099424508112336109 : Int) * 59770220781897434680315781538037722171717138891589575072837378436067863247077098033136756018603009452230866974948592754595711886295767633507312591275168890880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) + ((q11EdgeS003G017082P07LogUp - q11EdgeS003G017082P07LogDown) / q11EdgeS003G017082P07LogDown)) + ((q11EdgeS003G017082P07LogK : Rat) * L2.hi)) = N3.frac (2754231805752888859391914691007516852215264999678568798002746232650263329770145016729438822390958458114073989958670763120298968827954018387737283687198488099424508112336109) (5700132444562667339355066446117183892413820161017377383502710193259035420139035991014171220646191544745527932638987803897448719625069392538768061759488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17100397333688002018065199338351551677241460483052132150508130579777106260417107973042513661938574634236583797916963411692346158875208177616304185278464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (531270093362 : Int) * 17100397333688002018065199338351551677241460483052132150508130579777106260417107973042513661938574634236583797916963411692346158875208177616304185278464000000000000000000000 ≤ (8262695417227076987833316136534030052261855652663210870796727178679019234804798365909647040713449064671271703904173132350696203779149542279072758058308097601866021421261113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16918191198337509555369358834096857805733987746831553384478008157446167016450072303198673631899769588364802216907882057622582610788817946347242266793623187955691369359474688 rfl
  have hInt115 : (8262695417227076987833316136534030052261855652663210870796727178679019234804798365909647040713449064671271703904173132350696203779149542279072758058308097601866021421261113 : Int) * 1099511627776 < ((531270093362 : Int)+1) * 17100397333688002018065199338351551677241460483052132150508130579777106260417107973042513661938574634236583797916963411692346158875208177616304185278464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182206135350492462695840504254693871507472736220578766030122422330939243967035669843840030038805045871781581009081354069763548086390231269061918484840812044308630640525311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) + ((q11EdgeS003G017082P07LogK : Rat) * L2.lo))) = N3.frac (531270093362) 1099511627776 := root129_rdn_cert (531270093362 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5700132444562667339355066446117183892413820161017377383502710193259035420139035991014171220646191544745527932638987803897448719625069392538768061759488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((531270093366 : Int)-1) * 5700132444562667339355066446117183892413820161017377383502710193259035420139035991014171220646191544745527932638987803897448719625069392538768061759488000000000000000000000 < (2754231805752888859391914691007516852215264999678568798002746232650263329770145016729438822390958458114073989958670763120298968827954018387737283687198488099424508112336109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116707031817817728547895377393299191761879953078992876277690943506375044565985955293092937170407855030688307966135963287681680506113351313024928807285443422792272612163583 rfl
  have hInt119 : (2754231805752888859391914691007516852215264999678568798002746232650263329770145016729438822390958458114073989958670763120298968827954018387737283687198488099424508112336109 : Int) * 1099511627776 ≤ (531270093366 : Int) * 5700132444562667339355066446117183892413820161017377383502710193259035420139035991014171220646191544745527932638987803897448719625069392538768061759488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5583425412744849610807171068723884700651940207938384507225019249752660375573050035721078283475783689714839624672851840609767039118956041225743132952202556577207727387836416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) + ((q11EdgeS003G017082P07LogUp - q11EdgeS003G017082P07LogDown) / q11EdgeS003G017082P07LogDown)) + ((q11EdgeS003G017082P07LogK : Rat) * L2.hi))) = N3.frac (531270093366) 1099511627776 := root129_rup_cert (531270093366 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082P07LogPositive.lo = N3.frac (265635046681) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G017082P07LogPositive.hi = N3.frac (265635046683) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (531270093362 : Int) * 549755813888 = (265635046681 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) + ((q11EdgeS003G017082P07LogK : Rat) * L2.lo))) = q11EdgeS003G017082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (531270093366 : Int) * 549755813888 = (265635046683 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082P07LogY * q11EdgeS003G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P07LogY) * q11EdgeS003G017082P07LogP6) / ((1 : Rat) - (q11EdgeS003G017082P07LogY ^ 2))))) + ((q11EdgeS003G017082P07LogUp - q11EdgeS003G017082P07LogDown) / q11EdgeS003G017082P07LogDown)) + ((q11EdgeS003G017082P07LogK : Rat) * L2.hi))) = q11EdgeS003G017082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082P07LogValue : QI := ⟨((265635046681 : Rat) / 549755813888), ((265635046683 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082P07LogValue_exact : logI q11EdgeS003G017082P07LogArgument = q11EdgeS003G017082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P07LogArgument q11EdgeS003G017082P07LogK q11EdgeS003G017082P07LogPositive q11EdgeS003G017082P07LogValue q11EdgeS003G017082P07LogK_exact q11EdgeS003G017082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P07LogArgument = N3.frac (654220401912206468728453132641200964265129) (403532474111478610155140817912146437890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (403532474111478610155140817912146437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403532474111478610155140817912146437890624 rfl
  have hInt7 : (0 : Int) * 403532474111478610155140817912146437890625 < (654220401912206468728453132641200964265129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654220401912206468728453132641200964265128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P07LogPositive.lo = N3.frac (265635046681) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G017082P07LogPositive.hi = N3.frac (265635046683) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G017082P07LogValue.lo = N3.frac (265635046681) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G017082P07LogValue.hi = N3.frac (265635046683) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (265635046681 : Int) * 549755813888 = (265635046681 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G017082P07LogPositive.lo = q11EdgeS003G017082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (265635046683 : Int) * 549755813888 = (265635046683 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G017082P07LogPositive.hi = q11EdgeS003G017082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P07AtanMagnitude : Rat := ((787814325772094875123 : Rat) / 183218421618750000000)
def q11EdgeS003G017082P07AtanReduced : Rat := ((183218421618750000000 : Rat) / 787814325772094875123)
def q11EdgeS003G017082P07AtanRatio : Rat := ((-54940639297094875123 : Rat) / 3334475724707129500492)
def q11EdgeS003G017082P07AtanDown : Rat := ((-18116152803 : Rat) / 1099511627776)
def q11EdgeS003G017082P07AtanUp : Rat := ((-9058076401 : Rat) / 549755813888)
def q11EdgeS003G017082P07AtanIndex : Nat := 1
theorem q11EdgeS003G017082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P07AtanArgument = q11EdgeS003G017082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P07AtanArgument = N3.frac (787814325772094875123) (183218421618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183218421618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183218421618749999999 rfl
  have hInt5 : (0 : Int) * 183218421618750000000 ≤ (787814325772094875123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787814325772094875123 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P07AtanMagnitude = N3.frac (787814325772094875123) (183218421618750000000) := rfl
  have hInt8 : (183218421618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183218421618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (787814325772094875123 : Int) * 183218421618750000000 = (787814325772094875123 : Int) * 183218421618750000000 := rfl
  have hBridge11 : q11EdgeS003G017082P07AtanArgument = q11EdgeS003G017082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P07AtanMagnitude = q11EdgeS003G017082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P07AtanMagnitude = N3.frac (787814325772094875123) (183218421618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183218421618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183218421618749999999 rfl
  have hInt5 : (1 : Int) * 183218421618750000000 < (787814325772094875123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604595904153344875122 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183218421618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183218421618750000000 * (787814325772094875123 : Int) = (183218421618750000000 : Int) * 1 * (787814325772094875123 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P07AtanMagnitude) = N3.frac (183218421618750000000) (787814325772094875123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P07AtanReduced = N3.frac (183218421618750000000) (787814325772094875123) := rfl
  have hInt14 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183218421618750000000 : Int) * 787814325772094875123 = (183218421618750000000 : Int) * 787814325772094875123 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P07AtanMagnitude) = q11EdgeS003G017082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P07AtanIndex_exact : atIdx q11EdgeS003G017082P07AtanReduced = q11EdgeS003G017082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P07AtanReduced = N3.frac (183218421618750000000) (787814325772094875123) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (787814325772094875123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787814325772094875122 rfl
  have hInt12 : (1 : Int) * 787814325772094875123 ≤ (183218421618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677933047177905124877 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (787814325772094875123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787814325772094875122 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (183218421618750000000 : Int) * 8 < (3 : Int) * 787814325772094875123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897695604366284625368 rfl
  have hBridge25 : q11EdgeS003G017082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P07AtanIndex]
theorem q11EdgeS003G017082P07AtanRatio_exact : (q11EdgeS003G017082P07AtanReduced - (q11EdgeS003G017082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P07AtanReduced * ((q11EdgeS003G017082P07AtanIndex : Rat) / 4)) = q11EdgeS003G017082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P07AtanReduced = N3.frac (183218421618750000000) (787814325772094875123) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3151257303088379500492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183218421618750000000 : Int) * 4 - (1 : Int) * 787814325772094875123) * (3151257303088379500492 : Int) = (-54940639297094875123 : Int) * 787814325772094875123 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P07AtanReduced - ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-54940639297094875123) (3151257303088379500492) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183218421618750000000 : Int) * (1 : Int) * (787814325772094875123 : Int) = (45804605404687500000 : Int) * 787814325772094875123 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P07AtanReduced * ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (45804605404687500000) (787814325772094875123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 787814325772094875123 + (45804605404687500000 : Int) * 1) * (787814325772094875123 : Int) = (833618931176782375123 : Int) * 1 * 787814325772094875123 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P07AtanReduced * ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (833618931176782375123) (787814325772094875123) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3151257303088379500492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (787814325772094875123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3334475724707129500492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (833618931176782375123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-54940639297094875123 : Int) * 787814325772094875123 * (3334475724707129500492 : Int) = (-54940639297094875123 : Int) * 3151257303088379500492 * (833618931176782375123 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P07AtanReduced - ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P07AtanReduced * ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-54940639297094875123) (3334475724707129500492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P07AtanRatio = N3.frac (-54940639297094875123) (3334475724707129500492) := rfl
  have hInt35 : (3334475724707129500492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3334475724707129500492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-54940639297094875123 : Int) * 3334475724707129500492 = (-54940639297094875123 : Int) * 3334475724707129500492 := rfl
  have hBridge38 : ((q11EdgeS003G017082P07AtanReduced - ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P07AtanReduced * ((q11EdgeS003G017082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P07AtanDown_exact : rdn q11EdgeS003G017082P07AtanRatio = q11EdgeS003G017082P07AtanDown := by
  have hBridge1 : q11EdgeS003G017082P07AtanRatio = N3.frac (-54940639297094875123) (3334475724707129500492) := rfl
  have hInt2 : 0 < (3334475724707129500492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18116152803 : Int) * 3334475724707129500492 ≤ (-54940639297094875123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2085661840024957462628 rfl
  have hInt4 : (-54940639297094875123 : Int) * 1099511627776 < ((-18116152803 : Int)+1) * 3334475724707129500492 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248813884682172037863 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P07AtanRatio) = N3.frac (-18116152803) 1099511627776 := root129_rdn_cert (-18116152803 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18116152803 : Int) * 1099511627776 = (-18116152803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P07AtanRatio) = q11EdgeS003G017082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P07AtanUp_exact : rup q11EdgeS003G017082P07AtanRatio = q11EdgeS003G017082P07AtanUp := by
  have hBridge1 : q11EdgeS003G017082P07AtanRatio = N3.frac (-54940639297094875123) (3334475724707129500492) := rfl
  have hInt2 : 0 < (3334475724707129500492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18116152802 : Int)-1) * 3334475724707129500492 < (-54940639297094875123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2085661840024957462627 rfl
  have hInt4 : (-54940639297094875123 : Int) * 1099511627776 ≤ (-18116152802 : Int) * 3334475724707129500492 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1248813884682172037864 rfl
  have hBridge5 : (rup q11EdgeS003G017082P07AtanRatio) = N3.frac (-18116152802) 1099511627776 := root129_rup_cert (-18116152802 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P07AtanUp = N3.frac (-9058076401) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18116152802 : Int) * 549755813888 = (-9058076401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P07AtanRatio) = q11EdgeS003G017082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P07AtanH0 : Rat := ((142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G017082P07AtanH1 : Rat := ((117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G017082P07AtanH2 : Rat := ((19431549770501298498040535901203276600978761213334155216514280231732078851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G017082P07AtanH3 : Rat := ((16073124233311136986661808368642235227671256884151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G017082P07AtanH4 : Rat := ((13295230260829486118956655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G017082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P07AtanP1 : Rat := ((328194992381644756809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G017082P07AtanP2 : Rat := ((107711953024387859961196121455800751862481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G017082P07AtanP3 : Rat := ((35350523602251051622276818252600198060854041882067915056383129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G017082P07AtanP4 : Rat := ((11601864824327937052416644629545917210672302709492818522312850670804976790335475361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G017082P07AtanP5 : Rat := ((3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G017082P07AtanP6 : Rat := ((1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G017082P07AtanH6_exact : hsum (-q11EdgeS003G017082P07AtanDown ^ 2) 6 0 = q11EdgeS003G017082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge8 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (-328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P07AtanH5_exact : hsum (-q11EdgeS003G017082P07AtanDown ^ 2) 5 1 = q11EdgeS003G017082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge8 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (-328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-328194992381644756809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH6)) = q11EdgeS003G017082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P07AtanDown ^ 2) 5 0 q11EdgeS003G017082P07AtanH6 q11EdgeS003G017082P07AtanH5 q11EdgeS003G017082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0542f6d6bf061250 : q11EdgeS003G017082P07AtanH4 = N3.frac (13295230260829486118956655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanH4_exact : hsum (-q11EdgeS003G017082P07AtanDown ^ 2) 4 2 = q11EdgeS003G017082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge8 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (-328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P07AtanH4 = N3.frac (13295230260829486118956655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0542f6d6bf061250
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-328194992381644756809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-328194992381644756809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH5) = N3.frac (-328194992381644756809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-328194992381644756809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295230260829486118956655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH5)) = N3.frac (13295230260829486118956655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295230260829486118956655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295230260829486118956655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH5)) = q11EdgeS003G017082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P07AtanDown ^ 2) 4 1 q11EdgeS003G017082P07AtanH5 q11EdgeS003G017082P07AtanH4 q11EdgeS003G017082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_513acfecb56bfecb : q11EdgeS003G017082P07AtanH3 = N3.frac (16073124233311136986661808368642235227671256884151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanH3_exact : hsum (-q11EdgeS003G017082P07AtanDown ^ 2) 3 3 = q11EdgeS003G017082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge8 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (-328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P07AtanH3 = N3.frac (16073124233311136986661808368642235227671256884151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_513acfecb56bfecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P07AtanH4 = N3.frac (13295230260829486118956655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0542f6d6bf061250
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-328194992381644756809 : Int) * (13295230260829486118956655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-484825332685016225532113033839712649143012655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH4) = N3.frac (-484825332685016225532113033839712649143012655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-484825332685016225532113033839712649143012655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073124233311136986661808368642235227671256884151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH4)) = N3.frac (16073124233311136986661808368642235227671256884151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073124233311136986661808368642235227671256884151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073124233311136986661808368642235227671256884151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH4)) = q11EdgeS003G017082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P07AtanDown ^ 2) 3 2 q11EdgeS003G017082P07AtanH4 q11EdgeS003G017082P07AtanH3 q11EdgeS003G017082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a78948cec31307f : q11EdgeS003G017082P07AtanH2 = N3.frac (19431549770501298498040535901203276600978761213334155216514280231732078851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanH2_exact : hsum (-q11EdgeS003G017082P07AtanDown ^ 2) 2 4 = q11EdgeS003G017082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge8 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (-328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P07AtanH2 = N3.frac (19431549770501298498040535901203276600978761213334155216514280231732078851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a78948cec31307f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P07AtanH3 = N3.frac (16073124233311136986661808368642235227671256884151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_513acfecb56bfecb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-328194992381644756809 : Int) * (16073124233311136986661808368642235227671256884151 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-753588412185825475147321393765414624712330459530664564677596497347737 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH3) = N3.frac (-753588412185825475147321393765414624712330459530664564677596497347737) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-753588412185825475147321393765414624712330459530664564677596497347737 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19431549770501298498040535901203276600978761213334155216514280231732078851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH3)) = N3.frac (19431549770501298498040535901203276600978761213334155216514280231732078851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19431549770501298498040535901203276600978761213334155216514280231732078851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19431549770501298498040535901203276600978761213334155216514280231732078851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH3)) = q11EdgeS003G017082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P07AtanDown ^ 2) 2 3 q11EdgeS003G017082P07AtanH3 q11EdgeS003G017082P07AtanH2 q11EdgeS003G017082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6b11f321b46b9b1 : q11EdgeS003G017082P07AtanH1 = N3.frac (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanH1_exact : hsum (-q11EdgeS003G017082P07AtanDown ^ 2) 1 5 = q11EdgeS003G017082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge8 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (-328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P07AtanH1 = N3.frac (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6b11f321b46b9b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P07AtanH2 = N3.frac (19431549770501298498040535901203276600978761213334155216514280231732078851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a78948cec31307f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-328194992381644756809 : Int) * (19431549770501298498040535901203276600978761213334155216514280231732078851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-6377337328893224583138973523074519441470769877434612819247657904199118984362379589933907146459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH2) = N3.frac (-6377337328893224583138973523074519441470769877434612819247657904199118984362379589933907146459) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-6377337328893224583138973523074519441470769877434612819247657904199118984362379589933907146459 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH2)) = N3.frac (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH2)) = q11EdgeS003G017082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P07AtanDown ^ 2) 1 4 q11EdgeS003G017082P07AtanH2 q11EdgeS003G017082P07AtanH1 q11EdgeS003G017082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f4e0bb3c1ed4390 : q11EdgeS003G017082P07AtanH0 = N3.frac (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanH0_exact : hsum (-q11EdgeS003G017082P07AtanDown ^ 2) 0 6 = q11EdgeS003G017082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge8 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (-328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P07AtanH0 = N3.frac (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f4e0bb3c1ed4390
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P07AtanH1 = N3.frac (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6b11f321b46b9b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-328194992381644756809 : Int) * (117460154963663374857976776918756142744824336419983598508629545456509487560982143112493113060072303 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-12849944887815437959353817455483236286338937860461733123033442580885795193874136079053257635388197822001737295463853709 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH1) = N3.frac (-12849944887815437959353817455483236286338937860461733123033442580885795193874136079053257635388197822001737295463853709) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-12849944887815437959353817455483236286338937860461733123033442580885795193874136079053257635388197822001737295463853709 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH1)) = N3.frac (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P07AtanDown ^ 2)) * q11EdgeS003G017082P07AtanH1)) = q11EdgeS003G017082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P07AtanDown ^ 2) 0 5 q11EdgeS003G017082P07AtanH1 q11EdgeS003G017082P07AtanH0 q11EdgeS003G017082P07AtanH1_exact hBridge33
theorem q11EdgeS003G017082P07AtanP0_exact : (q11EdgeS003G017082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b690b199a1bc9a22 : q11EdgeS003G017082P07AtanP1 = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanP1_exact : (q11EdgeS003G017082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P07AtanP1 = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b690b199a1bc9a22
  have hBridge2 : q11EdgeS003G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge10 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (328194992381644756809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07AtanP0 * (q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328194992381644756809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (328194992381644756809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P07AtanP0 * (q11EdgeS003G017082P07AtanDown ^ 2)) = q11EdgeS003G017082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07AtanDown ^ 2) 0 q11EdgeS003G017082P07AtanP0 q11EdgeS003G017082P07AtanP1 q11EdgeS003G017082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3033d57c1237526f : q11EdgeS003G017082P07AtanP2 = N3.frac (107711953024387859961196121455800751862481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanP2_exact : (q11EdgeS003G017082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P07AtanP2 = N3.frac (107711953024387859961196121455800751862481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3033d57c1237526f
  have hBridge2 : q11EdgeS003G017082P07AtanP1 = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b690b199a1bc9a22
  have hBridge3 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge10 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328194992381644756809 : Int) * (328194992381644756809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (107711953024387859961196121455800751862481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07AtanP1 * (q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (107711953024387859961196121455800751862481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107711953024387859961196121455800751862481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (107711953024387859961196121455800751862481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P07AtanP1 * (q11EdgeS003G017082P07AtanDown ^ 2)) = q11EdgeS003G017082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07AtanDown ^ 2) 1 q11EdgeS003G017082P07AtanP1 q11EdgeS003G017082P07AtanP2 q11EdgeS003G017082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9d3563679b4260f5 : q11EdgeS003G017082P07AtanP3 = N3.frac (35350523602251051622276818252600198060854041882067915056383129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanP3_exact : (q11EdgeS003G017082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P07AtanP3 = N3.frac (35350523602251051622276818252600198060854041882067915056383129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d3563679b4260f5
  have hBridge2 : q11EdgeS003G017082P07AtanP2 = N3.frac (107711953024387859961196121455800751862481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3033d57c1237526f
  have hBridge3 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge10 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107711953024387859961196121455800751862481 : Int) * (328194992381644756809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (35350523602251051622276818252600198060854041882067915056383129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07AtanP2 * (q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (35350523602251051622276818252600198060854041882067915056383129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35350523602251051622276818252600198060854041882067915056383129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (35350523602251051622276818252600198060854041882067915056383129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P07AtanP2 * (q11EdgeS003G017082P07AtanDown ^ 2)) = q11EdgeS003G017082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07AtanDown ^ 2) 2 q11EdgeS003G017082P07AtanP2 q11EdgeS003G017082P07AtanP3 q11EdgeS003G017082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edf8b80f871bf43d : q11EdgeS003G017082P07AtanP4 = N3.frac (11601864824327937052416644629545917210672302709492818522312850670804976790335475361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanP4_exact : (q11EdgeS003G017082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P07AtanP4 = N3.frac (11601864824327937052416644629545917210672302709492818522312850670804976790335475361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edf8b80f871bf43d
  have hBridge2 : q11EdgeS003G017082P07AtanP3 = N3.frac (35350523602251051622276818252600198060854041882067915056383129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d3563679b4260f5
  have hBridge3 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge10 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35350523602251051622276818252600198060854041882067915056383129 : Int) * (328194992381644756809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11601864824327937052416644629545917210672302709492818522312850670804976790335475361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07AtanP3 * (q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (11601864824327937052416644629545917210672302709492818522312850670804976790335475361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11601864824327937052416644629545917210672302709492818522312850670804976790335475361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11601864824327937052416644629545917210672302709492818522312850670804976790335475361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P07AtanP3 * (q11EdgeS003G017082P07AtanDown ^ 2)) = q11EdgeS003G017082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07AtanDown ^ 2) 3 q11EdgeS003G017082P07AtanP3 q11EdgeS003G017082P07AtanP4 q11EdgeS003G017082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5de4b4061e4443a6 : q11EdgeS003G017082P07AtanP5 = N3.frac (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanP5_exact : (q11EdgeS003G017082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P07AtanP5 = N3.frac (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5de4b4061e4443a6
  have hBridge2 : q11EdgeS003G017082P07AtanP4 = N3.frac (11601864824327937052416644629545917210672302709492818522312850670804976790335475361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edf8b80f871bf43d
  have hBridge3 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge10 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11601864824327937052416644629545917210672302709492818522312850670804976790335475361 : Int) * (328194992381644756809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07AtanP4 * (q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P07AtanP4 * (q11EdgeS003G017082P07AtanDown ^ 2)) = q11EdgeS003G017082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07AtanDown ^ 2) 4 q11EdgeS003G017082P07AtanP4 q11EdgeS003G017082P07AtanP5 q11EdgeS003G017082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ee92cfd2f780b2b : q11EdgeS003G017082P07AtanP6 = N3.frac (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanP6_exact : (q11EdgeS003G017082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P07AtanP6 = N3.frac (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ee92cfd2f780b2b
  have hBridge2 : q11EdgeS003G017082P07AtanP5 = N3.frac (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5de4b4061e4443a6
  have hBridge3 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18116152803 : Int) * (-18116152803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (328194992381644756809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P07AtanDown ^ 2) = (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanDown) := pow_two q11EdgeS003G017082P07AtanDown
  have hBridge10 : (q11EdgeS003G017082P07AtanDown ^ 2) = N3.frac (328194992381644756809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3807673937633179585705911308094875887976086172329452485944336348082092625739234896834063987674256483049 : Int) * (328194992381644756809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P07AtanP5 * (q11EdgeS003G017082P07AtanDown ^ 2)) = N3.frac (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P07AtanP5 * (q11EdgeS003G017082P07AtanDown ^ 2)) = q11EdgeS003G017082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P07AtanDown ^ 2) 5 q11EdgeS003G017082P07AtanP5 q11EdgeS003G017082P07AtanP6 q11EdgeS003G017082P07AtanP5_exact hBridge19
def q11EdgeS003G017082P07AtanSeries : QI := ⟨((-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109 : Rat) / (715 * 2 ^ 520)), ((-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G017082P07AtanShifted : QI := ⟨((53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923 : Rat) / (68187713623046875 * 2 ^ 520)), ((53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G017082P07AtanPositive : QI := ⟨((314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379 : Rat) / (68187713623046875 * 2 ^ 520)), ((314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G017082P07AtanValue : QI := ⟨((368966612803 : Rat) / 274877906944), ((737933225607 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7e6afaff1b806ca7 : q11EdgeS003G017082P07AtanSeries.lo = N3.frac (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1787d98d3b2d8015 : q11EdgeS003G017082P07AtanSeries.hi = N3.frac (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanSeries_exact : atser q11EdgeS003G017082P07AtanRatio = q11EdgeS003G017082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P07AtanRatio q11EdgeS003G017082P07AtanDown q11EdgeS003G017082P07AtanUp q11EdgeS003G017082P07AtanH0 q11EdgeS003G017082P07AtanP6 q11EdgeS003G017082P07AtanSeries
    q11EdgeS003G017082P07AtanDown_exact q11EdgeS003G017082P07AtanUp_exact q11EdgeS003G017082P07AtanH0_exact q11EdgeS003G017082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P07AtanDown = N3.frac (-18116152803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082P07AtanUp = N3.frac (-9058076401) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G017082P07AtanH0 = N3.frac (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f4e0bb3c1ed4390
  have hBridge7 : q11EdgeS003G017082P07AtanP6 = N3.frac (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ee92cfd2f780b2b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-18116152803 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18116152802 rfl
  have hBridge11 : q11EdgeS003G017082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-18116152803 : Int) * (142010893349892156993116200642710169851847479667746831472563231167154733415732391568551441172772192531152672721205648281971 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-2572691043617182859658558109978144245078152813511337269676044997903587185304138129812506757651806563003697156739211342662861066014713 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanH0) = N3.frac (-2572691043617182859658558109978144245078152813511337269676044997903587185304138129812506757651806563003697156739211342662861066014713) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P07AtanDown) = N3.frac (18116152803) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18116152803) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18116152803 : Int) * (1249659518953308667001297132149063221066896478884646614435183139230458340922436604770639011814203259663301079591127235830641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22639022797081614433819742645218113086155265296456921077764403289588207135876729503105415105979028497761048689267725767322908985436723 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P07AtanDown) * q11EdgeS003G017082P07AtanP6) = N3.frac (22639022797081614433819742645218113086155265296456921077764403289588207135876729503105415105979028497761048689267725767322908985436723) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22639022797081614433819742645218113086155265296456921077764403289588207135876729503105415105979028497761048689267725767322908985436723 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22639022797081614433819742645218113086155265296456921077764403289588207135876729503105415105979028497761048689267725767322908985436723 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P07AtanDown) * q11EdgeS003G017082P07AtanP6) / (13 : Rat)) = N3.frac (22639022797081614433819742645218113086155265296456921077764403289588207135876729503105415105979028497761048689267725767322908985436723) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-2572691043617182859658558109978144245078152813511337269676044997903587185304138129812506757651806563003697156739211342662861066014713 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22639022797081614433819742645218113086155265296456921077764403289588207135876729503105415105979028497761048689267725767322908985436723 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanH0) - (((-q11EdgeS003G017082P07AtanDown) * q11EdgeS003G017082P07AtanP6) / (13 : Rat))) = N3.frac (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-2572691043617182859658558109978144245078152813511337269676044997903587185304138129812506757651806563003697156739211342662861066014713 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22639022797081614433819742645218113086155265296456921077764403289588207135876729503105415105979028497761048689267725767322908985436723 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-40432504170761540291971249026315589669260722366815172827793902579535114943940787927704744520104419804676507764012588317158974534844809375326832529489684557579 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanH0) + (((-q11EdgeS003G017082P07AtanDown) * q11EdgeS003G017082P07AtanP6) / (13 : Rat))) = N3.frac (-40432504170761540291971249026315589669260722366815172827793902579535114943940787927704744520104419804676507764012588317158974534844809375326832529489684557579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9058076401 : Int) * 1099511627776 - (-18116152803 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G017082P07AtanUp - q11EdgeS003G017082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-40432504170761540291971249026315589669260722366815172827793902579535114943940787927704744520104419804676507764012588317158974534844809375326832529489684557579 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanH0) + (((-q11EdgeS003G017082P07AtanDown) * q11EdgeS003G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P07AtanUp - q11EdgeS003G017082P07AtanDown)) = N3.frac (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P07AtanSeries.lo = N3.frac (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e6afaff1b806ca7
  have hBridge53 : q11EdgeS003G017082P07AtanSeries.hi = N3.frac (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1787d98d3b2d8015
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanH0) - (((-q11EdgeS003G017082P07AtanDown) * q11EdgeS003G017082P07AtanP6) / (13 : Rat))) = q11EdgeS003G017082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P07AtanDown * q11EdgeS003G017082P07AtanH0) + (((-q11EdgeS003G017082P07AtanDown) * q11EdgeS003G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P07AtanUp - q11EdgeS003G017082P07AtanDown)) = q11EdgeS003G017082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_76c1a0acc34ecb6c : q11EdgeS003G017082P07AtanShifted.lo = N3.frac (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7dbbf558e25dc07 : q11EdgeS003G017082P07AtanShifted.hi = N3.frac (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanShifted_exact : atanS q11EdgeS003G017082P07AtanReduced = q11EdgeS003G017082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P07AtanReduced q11EdgeS003G017082P07AtanRatio q11EdgeS003G017082P07AtanIndex q11EdgeS003G017082P07AtanSeries q11EdgeS003G017082P07AtanShifted
    q11EdgeS003G017082P07AtanIndex_exact q11EdgeS003G017082P07AtanRatio_exact q11EdgeS003G017082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P07AtanSeries.lo = N3.frac (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e6afaff1b806ca7
  have hBridge9 : q11EdgeS003G017082P07AtanSeries.hi = N3.frac (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1787d98d3b2d8015
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-40432504170761540291973739318823268646848442538506146820233379658717725205259342012066599222889366244921849359674246010293728250200628825161238049478082597109 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P07AtanSeries.lo) = N3.frac (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-40432504168529490078495314580877747649958608458204925155788448206670817717808647134448612101718400940986111004633312061407168799474564072716141405495687081739 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P07AtanSeries.hi) = N3.frac (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P07AtanShifted.lo = N3.frac (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76c1a0acc34ecb6c
  have hBridge21 : q11EdgeS003G017082P07AtanShifted.hi = N3.frac (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7dbbf558e25dc07
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P07AtanSeries.lo) = q11EdgeS003G017082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P07AtanSeries.hi) = q11EdgeS003G017082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2355741db1619e39 : q11EdgeS003G017082P07AtanPositive.lo = N3.frac (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c29b534fa094748 : q11EdgeS003G017082P07AtanPositive.hi = N3.frac (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P07AtanPositive_exact : atanP q11EdgeS003G017082P07AtanMagnitude = q11EdgeS003G017082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P07AtanMagnitude q11EdgeS003G017082P07AtanReduced q11EdgeS003G017082P07AtanShifted q11EdgeS003G017082P07AtanPositive
    q11EdgeS003G017082P07AtanReduced_exact q11EdgeS003G017082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P07AtanMagnitude = N3.frac (787814325772094875123) (183218421618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183218421618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183218421618749999999 rfl
  have hInt7 : (1 : Int) * 183218421618750000000 < (787814325772094875123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604595904153344875122 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P07AtanShifted.lo = N3.frac (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76c1a0acc34ecb6c
  have hBridge24 : q11EdgeS003G017082P07AtanShifted.hi = N3.frac (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7dbbf558e25dc07
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (53480682056180224138719475992748920683091861998653714812143302855012197681632965550448390127466281490119243613788022506804033472972848182268440223116673269015509194886515941 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P07AtanShifted.hi) = N3.frac (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (53480682055967359242099035026625443992503684017120242959383695760090191946696467266019254757469229356444300786743166058087361880892639063812397087912148950730903173937328923 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P07AtanShifted.lo) = N3.frac (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P07AtanPositive.lo = N3.frac (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2355741db1619e39
  have hBridge46 : q11EdgeS003G017082P07AtanPositive.hi = N3.frac (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c29b534fa094748
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P07AtanShifted.hi) = q11EdgeS003G017082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P07AtanShifted.lo) = q11EdgeS003G017082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P07AtanValue_exact : atanI q11EdgeS003G017082P07AtanArgument = q11EdgeS003G017082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P07AtanArgument q11EdgeS003G017082P07AtanMagnitude q11EdgeS003G017082P07AtanPositive q11EdgeS003G017082P07AtanValue
    q11EdgeS003G017082P07AtanMagnitude_exact q11EdgeS003G017082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P07AtanArgument = N3.frac (787814325772094875123) (183218421618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183218421618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183218421618749999999 rfl
  have hInt7 : (0 : Int) * 183218421618750000000 ≤ (787814325772094875123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787814325772094875123 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P07AtanPositive.lo = N3.frac (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2355741db1619e39
  have hBridge10 : q11EdgeS003G017082P07AtanPositive.hi = N3.frac (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c29b534fa094748
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1475866451212 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154716401231323520625919397279890935340313166570690482515212557724809654631921356986179044610755541538371528649068225343060764376943202191381189860633538490046939637538095104 rfl
  have hInt13 : (314160158871764171575137168894003435776105484254234008328932607092172201591140076554450116978881136787447055211574725023517065185118137459114159332099436955484251435782468379 : Int) * 1099511627776 < ((1475866451212 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79331027233250623080023666043282404043176739721388649932842775094063911811012873687974766990546605697916869266052319734098269466087603411931799862006845509953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P07AtanPositive.lo) = N3.frac (1475866451212) 1099511627776 := root129_rdn_cert (1475866451212 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1475866451214 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154716403032949730056668428117532680492883777371738920461398451355588602662082739969785587739169363155621265575543309144016904327231952172736553725933475968465351245134036991 rfl
  have hInt17 : (314160158871977036472927847002449783185223377552383346878609663718554602988316851502973620181092860074492767096626092208415178766773949302955997636519115301785422405344857317 : Int) * 1099511627776 ≤ (1475866451214 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79331025431624413649274635205640658890606128920340211986656881463284963780851490704368223862132784080667132339577235933142129515798853430576435996706908031534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS003G017082P07AtanPositive.hi) = N3.frac (1475866451214) 1099511627776 := root129_rup_cert (1475866451214 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P07AtanValue.lo = N3.frac (368966612803) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G017082P07AtanValue.hi = N3.frac (737933225607) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1475866451212 : Int) * 274877906944 = (368966612803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P07AtanPositive.lo) = q11EdgeS003G017082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1475866451214 : Int) * 549755813888 = (737933225607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P07AtanPositive.hi) = q11EdgeS003G017082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P07 : EV := ⟨⟨((-304241500577 : Rat) / 549755813888), ((-304241500575 : Rat) / 549755813888)⟩, ⟨((265635046681 : Rat) / 1099511627776), ((265635046683 : Rat) / 1099511627776)⟩, ⟨((368966612803 : Rat) / 274877906944), ((737933225607 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G017082P07AtU_exact : edge q11EdgeS003G017082P07U q11EdgeS003G017082Y = q11EdgeS003G017082P07 := by
  refine q11Edge082_exact q11EdgeS003G017082P07U q11EdgeS003G017082Y q11EdgeS003G017082P07LogArgument q11EdgeS003G017082P07AtanArgument q11EdgeS003G017082P07LogValue q11EdgeS003G017082P07AtanValue q11EdgeS003G017082P07
    q11EdgeS003G017082P07LogArgument_exact q11EdgeS003G017082P07AtanArgument_exact q11EdgeS003G017082P07LogValue_exact q11EdgeS003G017082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P07U = N3.frac (787814325772094875123) (635242059463539150625) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (635242059463539150625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635242059463539150624 rfl
  have hInt18 : (0 : Int) * 635242059463539150625 ≤ (787814325772094875123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787814325772094875123 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P07LogValue.lo = N3.frac (265635046681) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G017082P07LogValue.hi = N3.frac (265635046683) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (265635046681 : Int) * (1099511627776 : Int) = (265635046681 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.lo) = N3.frac (265635046681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (265635046683 : Int) * (1099511627776 : Int) = (265635046683 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.hi) = N3.frac (265635046683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P07AtanValue.lo = N3.frac (368966612803) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G017082P07AtanValue.hi = N3.frac (737933225607) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((265635046681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-833876581095 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.lo) - (1 : Rat)) = N3.frac (-833876581095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (139691206166506903365119639552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (787814325772094875123 : Int) * (-833876581095 : Int) * (139691206166506903365119639552000 : Int) = (-131387983302499404124707641519937 : Int) * 635242059463539150625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.lo) - (1 : Rat))) = N3.frac (-131387983302499404124707641519937) (139691206166506903365119639552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (368966612803 : Int) * (2182675096351670365079994368 : Int) = (845018505347276696685703125 : Int) * 1016387295141662641 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.lo) = N3.frac (845018505347276696685703125) (2182675096351670365079994368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (139691206166506903365119639552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (139691206166506903365119639552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-131387983302499404124707641519937 : Int) * 2182675096351670365079994368 + (845018505347276696685703125 : Int) * 139691206166506903365119639552000) * (139691206166506903365119639552000 : Int) = (-77306798960273695536822641519937 : Int) * 139691206166506903365119639552000 * 2182675096351670365079994368 := rfl
  have hBridge57 : ((q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.lo)) = N3.frac (-77306798960273695536822641519937) (139691206166506903365119639552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((265635046683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-833876581093 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.hi) - (1 : Rat)) = N3.frac (-833876581093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (635242059463539150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (787814325772094875123 : Int) * (-833876581093 : Int) * (698456030832534516825598197760000 : Int) = (-656939916510921391971994017849439 : Int) * 635242059463539150625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.hi) - (1 : Rat))) = N3.frac (-656939916510921391971994017849439) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (737933225607 : Int) * (4365350192703340730159988736 : Int) = (1690037010696843623641640625 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.hi) = N3.frac (1690037010696843623641640625) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-656939916510921391971994017849439 : Int) * 4365350192703340730159988736 + (1690037010696843623641640625 : Int) * 698456030832534516825598197760000) * (698456030832534516825598197760000 : Int) = (-386533994799426412189331517849439 : Int) * 698456030832534516825598197760000 * 4365350192703340730159988736 := rfl
  have hBridge77 : ((q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.hi)) = N3.frac (-386533994799426412189331517849439) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (139691206166506903365119639552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-608483001154 : Int) * 139691206166506903365119639552000 ≤ (-77306798960273695536822641519937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55756658300171392269626416037888 rfl
  have hInt80 : (-77306798960273695536822641519937 : Int) * 1099511627776 < ((-608483001154 : Int)+1) * 139691206166506903365119639552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83934547866335511095493223514111 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.lo))) = N3.frac (-608483001154) 1099511627776 := root129_rdn_cert (-608483001154 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (698456030832534516825598197760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-608483001150 : Int)-1) * 698456030832534516825598197760000 < (-386533994799426412189331517849439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318738792418271941924131843342335 rfl
  have hInt84 : (-386533994799426412189331517849439 : Int) * 1099511627776 ≤ (-608483001150 : Int) * 698456030832534516825598197760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379717238414262574901466354417664 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.hi))) = N3.frac (-608483001150) 1099511627776 := root129_rup_cert (-608483001150 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P07.g.lo = N3.frac (-304241500577) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-608483001154 : Int) * 549755813888 = (-304241500577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.lo))) = q11EdgeS003G017082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P07.g.hi = N3.frac (-304241500575) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-608483001150 : Int) * 549755813888 = (-304241500575 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P07AtanValue.hi))) = q11EdgeS003G017082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P07.l.lo = N3.frac (265635046681) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265635046681 : Int) * 1099511627776 = (265635046681 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.lo) = q11EdgeS003G017082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P07.l.hi = N3.frac (265635046683) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (265635046683 : Int) * 1099511627776 = (265635046683 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P07LogValue.hi) = q11EdgeS003G017082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P07.a.lo = N3.frac (368966612803) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (368966612803 : Int) * 274877906944 = (368966612803 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G017082P07AtanValue.lo = q11EdgeS003G017082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P07.a.hi = N3.frac (737933225607) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (737933225607 : Int) * 549755813888 = (737933225607 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G017082P07AtanValue.hi = q11EdgeS003G017082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P07_exact : edge (q11EdgeS003G017082X - pinnedEdge 7) q11EdgeS003G017082Y = q11EdgeS003G017082P07 := by
  rw [q11EdgeS003G017082P07U_exact]
  exact q11EdgeS003G017082P07AtU_exact

end Li2Lean.P0.Q11Data
end
