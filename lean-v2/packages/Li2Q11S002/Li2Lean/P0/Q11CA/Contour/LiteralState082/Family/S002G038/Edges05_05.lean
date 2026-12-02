/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082P05U : Rat := ((951802673684494990717 : Rat) / 630191500502833602500)
def q11EdgeS002G038082P05LogArgument : Rat := ((922943796999771812401541215398665916174089 : Rat) / 397141327306012924672599131803128006250000)
def q11EdgeS002G038082P05AtanArgument : Rat := ((951802673684494990717 : Rat) / 130443349262500000000)
theorem q11EdgeS002G038082P05U_exact : q11EdgeS002G038082X - pinnedEdge 5 = q11EdgeS002G038082P05U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (28 : Int) * 1260383001005667205000) * (630191500502833602500 : Int) = (951802673684494990717 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 5) = N3.frac (951802673684494990717) (630191500502833602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P05U = N3.frac (951802673684494990717) (630191500502833602500) := rfl
  have hInt9 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (951802673684494990717 : Int) * 630191500502833602500 = (951802673684494990717 : Int) * 630191500502833602500 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 5) = q11EdgeS002G038082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P05LogArgument_exact : q11EdgeS002G038082P05U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P05LogArgument := by
  have hBridge1 : q11EdgeS002G038082P05U = N3.frac (951802673684494990717) (630191500502833602500) := rfl
  have hInt2 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951802673684494990717 : Int) * (951802673684494990717 : Int) * (397141327306012924672599131803128006250000 : Int) = (905928329632953253107634965398665916174089 : Int) * 630191500502833602500 * 630191500502833602500 := rfl
  have hBridge6 : (q11EdgeS002G038082P05U * q11EdgeS002G038082P05U) = N3.frac (905928329632953253107634965398665916174089) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05U ^ 2) = (q11EdgeS002G038082P05U * q11EdgeS002G038082P05U) := pow_two q11EdgeS002G038082P05U
  have hBridge8 : (q11EdgeS002G038082P05U ^ 2) = N3.frac (905928329632953253107634965398665916174089) (397141327306012924672599131803128006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((905928329632953253107634965398665916174089 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 397141327306012924672599131803128006250000) * (397141327306012924672599131803128006250000 : Int) = (922943796999771812401541215398665916174089 : Int) * 397141327306012924672599131803128006250000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P05U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (922943796999771812401541215398665916174089) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P05LogArgument = N3.frac (922943796999771812401541215398665916174089) (397141327306012924672599131803128006250000) := rfl
  have hInt23 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (922943796999771812401541215398665916174089 : Int) * 397141327306012924672599131803128006250000 = (922943796999771812401541215398665916174089 : Int) * 397141327306012924672599131803128006250000 := rfl
  have hBridge26 : ((q11EdgeS002G038082P05U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P05AtanArgument_exact : q11EdgeS002G038082P05U / q11EdgeS002G038082Y = q11EdgeS002G038082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P05U = N3.frac (951802673684494990717) (630191500502833602500) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (951802673684494990717 : Int) * 252076600201133441 * (130443349262500000000 : Int) = (951802673684494990717 : Int) * 630191500502833602500 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P05U / q11EdgeS002G038082Y) = N3.frac (951802673684494990717) (130443349262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P05AtanArgument = N3.frac (951802673684494990717) (130443349262500000000) := rfl
  have hInt10 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (951802673684494990717 : Int) * 130443349262500000000 = (951802673684494990717 : Int) * 130443349262500000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P05U / q11EdgeS002G038082Y) = q11EdgeS002G038082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P05LogK : Int := 1
def q11EdgeS002G038082P05LogDown : Rat := ((1277615003541 : Rat) / 1099511627776)
def q11EdgeS002G038082P05LogUp : Rat := ((638807501771 : Rat) / 549755813888)
def q11EdgeS002G038082P05LogY : Rat := ((178103375765 : Rat) / 2377126631317)
theorem q11EdgeS002G038082P05LogK_exact : logRed q11EdgeS002G038082P05LogArgument = q11EdgeS002G038082P05LogK := by
  have hBridge1 : q11EdgeS002G038082P05LogArgument = N3.frac (922943796999771812401541215398665916174089) (397141327306012924672599131803128006250000) := rfl
  have hInt2 : (397141327306012924672599131803128006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (171263117117643772597784904588899887058809 : Int) * 922943796999771812401541215398665916174089 + (-398010030008230661231478696225920814874276 : Int) * 397141327306012924672599131803128006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P05LogArgument.num = (922943796999771812401541215398665916174089 : Int) ∧ q11EdgeS002G038082P05LogArgument.den = (397141327306012924672599131803128006250000 : Nat) := N3.canonical hInt2 (171263117117643772597784904588899887058809) (-398010030008230661231478696225920814874276) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 922943796999771812401541215398665916174089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (922943796999771812401541215398665916174089 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 922943796999771812401541215398665916174089 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397141327306012924672599131803128006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397141327306012924672599131803128006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397141327306012924672599131803128006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (794282654612025849345198263606256012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (922943796999771812401541215398665916174089 : Int) * 1 * (794282654612025849345198263606256012500000 : Int) = (922943796999771812401541215398665916174089 : Int) * 397141327306012924672599131803128006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P05LogArgument / pow2z (1 : Int)) = N3.frac (922943796999771812401541215398665916174089) (794282654612025849345198263606256012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (794282654612025849345198263606256012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794282654612025849345198263606256012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (922943796999771812401541215398665916174089 : Int) * 3 ≤ (4 : Int) * 794282654612025849345198263606256012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408299227448787960176169408229026301477733 rfl
  have hBridge42 : (q11EdgeS002G038082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (794282654612025849345198263606256012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794282654612025849345198263606256012499999 rfl
  have hInt45 : (2 : Int) * 794282654612025849345198263606256012500000 ≤ (922943796999771812401541215398665916174089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1180266081775263738514227118983485723522267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 922943796999771812401541215398665916174089 : Int) - (Nat.log2 397141327306012924672599131803128006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G038082P05LogDown_exact : rdn (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK) = q11EdgeS002G038082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogArgument = N3.frac (922943796999771812401541215398665916174089) (397141327306012924672599131803128006250000) := rfl
  have hInt10 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794282654612025849345198263606256012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (922943796999771812401541215398665916174089 : Int) * 1 * (794282654612025849345198263606256012500000 : Int) = (922943796999771812401541215398665916174089 : Int) * 397141327306012924672599131803128006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK) = N3.frac (922943796999771812401541215398665916174089) (794282654612025849345198263606256012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794282654612025849345198263606256012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277615003541 : Int) * 794282654612025849345198263606256012500000 ≤ (922943796999771812401541215398665916174089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282925061831273385486771431442922321396064 rfl
  have hInt18 : (922943796999771812401541215398665916174089 : Int) * 1099511627776 < ((1277615003541 : Int)+1) * 794282654612025849345198263606256012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511357592780752463858426832163333691103935 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK)) = N3.frac (1277615003541) 1099511627776 := root129_rdn_cert (1277615003541 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P05LogDown = N3.frac (1277615003541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277615003541 : Int) * 1099511627776 = (1277615003541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK)) = q11EdgeS002G038082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P05LogUp_exact : rup (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK) = q11EdgeS002G038082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogArgument = N3.frac (922943796999771812401541215398665916174089) (397141327306012924672599131803128006250000) := rfl
  have hInt10 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794282654612025849345198263606256012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (922943796999771812401541215398665916174089 : Int) * 1 * (794282654612025849345198263606256012500000 : Int) = (922943796999771812401541215398665916174089 : Int) * 397141327306012924672599131803128006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK) = N3.frac (922943796999771812401541215398665916174089) (794282654612025849345198263606256012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794282654612025849345198263606256012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277615003542 : Int)-1) * 794282654612025849345198263606256012500000 < (922943796999771812401541215398665916174089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282925061831273385486771431442922321396063 rfl
  have hInt18 : (922943796999771812401541215398665916174089 : Int) * 1099511627776 ≤ (1277615003542 : Int) * 794282654612025849345198263606256012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511357592780752463858426832163333691103936 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK)) = N3.frac (1277615003542) 1099511627776 := root129_rup_cert (1277615003542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P05LogUp = N3.frac (638807501771) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277615003542 : Int) * 549755813888 = (638807501771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P05LogArgument / pow2z q11EdgeS002G038082P05LogK)) = q11EdgeS002G038082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P05LogY_exact : logCoordinate q11EdgeS002G038082P05LogDown = q11EdgeS002G038082P05LogY := by
  have hBridge1 : q11EdgeS002G038082P05LogDown = N3.frac (1277615003541) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277615003541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178103375765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P05LogDown - (1 : Rat)) = N3.frac (178103375765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277615003541 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377126631317 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P05LogDown + (1 : Rat)) = N3.frac (2377126631317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178103375765 : Int) * 1099511627776 * (2377126631317 : Int) = (178103375765 : Int) * 1099511627776 * (2377126631317 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P05LogDown - (1 : Rat)) / (q11EdgeS002G038082P05LogDown + (1 : Rat))) = N3.frac (178103375765) (2377126631317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P05LogDown = ((q11EdgeS002G038082P05LogDown - (1 : Rat)) / (q11EdgeS002G038082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P05LogDown = N3.frac (178103375765) (2377126631317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt23 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178103375765 : Int) * 2377126631317 = (178103375765 : Int) * 2377126631317 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P05LogDown = q11EdgeS002G038082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P05LogH0 : Rat := ((571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876 : Rat) / 570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451)
def q11EdgeS002G038082P05LogH1 : Rat := ((33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673 : Rat) / 100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459)
def q11EdgeS002G038082P05LogH2 : Rat := ((17934720584788105357475738573486584986787601961580035406316858269334438493856 : Rat) / 89313910360421954403022313367455381048414050699653975478640085284166426923655)
def q11EdgeS002G038082P05LogH3 : Rat := ((3175010662659690694722768401632265663810008995977279 : Rat) / 22128017425161216459650349181695630568740752257826853)
def q11EdgeS002G038082P05LogH4 : Rat := ((62443528546611592000716404 : Rat) / 559422371110334336070294411)
def q11EdgeS002G038082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P05LogP1 : Rat := ((31720812458888789335225 : Rat) / 5650731021316508445154489)
def q11EdgeS002G038082P05LogP2 : Rat := ((1006209943051994241399475382948509697425800625 : Rat) / 31930761075268710619986073855260650171343076851121)
def q11EdgeS002G038082P05LogP3 : Rat := ((31917796897821478140710705151521375081912705230503729481257139515625 : Rat) / 180432142142266574551560229025162385956392021615462576724525424816497832169)
def q11EdgeS002G038082P05LogP4 : Rat := ((1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625 : Rat) / 1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641)
def q11EdgeS002G038082P05LogP5 : Rat := ((32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625 : Rat) / 5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449)
def q11EdgeS002G038082P05LogP6 : Rat := ((1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625 : Rat) / 32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561)
theorem q11EdgeS002G038082P05LogH6_exact : hsum (q11EdgeS002G038082P05LogY ^ 2) 6 0 = q11EdgeS002G038082P05LogH6 := by
  have hBridge1 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt2 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge6 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge8 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P05LogH5_exact : hsum (q11EdgeS002G038082P05LogY ^ 2) 5 1 = q11EdgeS002G038082P05LogH5 := by
  have hBridge1 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt2 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge6 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge8 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31720812458888789335225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5650731021316508445154489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH6)) = q11EdgeS002G038082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 5 0 q11EdgeS002G038082P05LogH6 q11EdgeS002G038082P05LogH5 q11EdgeS002G038082P05LogH6_exact hBridge32
theorem q11EdgeS002G038082P05LogH4_exact : hsum (q11EdgeS002G038082P05LogY ^ 2) 4 2 = q11EdgeS002G038082P05LogH4 := by
  have hBridge1 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt2 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge6 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge8 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogH4 = N3.frac (62443528546611592000716404) (559422371110334336070294411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62158041234481592896699379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31720812458888789335225 : Int) * (1 : Int) * (62158041234481592896699379 : Int) = (31720812458888789335225 : Int) * 5650731021316508445154489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH5) = N3.frac (31720812458888789335225) (62158041234481592896699379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62158041234481592896699379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559422371110334336070294411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62158041234481592896699379 + (31720812458888789335225 : Int) * 9) * (559422371110334336070294411 : Int) = (62443528546611592000716404 : Int) * 9 * 62158041234481592896699379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH5)) = N3.frac (62443528546611592000716404) (559422371110334336070294411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559422371110334336070294411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559422371110334336070294411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62443528546611592000716404 : Int) * 559422371110334336070294411 = (62443528546611592000716404 : Int) * 559422371110334336070294411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH5)) = q11EdgeS002G038082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 4 1 q11EdgeS002G038082P05LogH5 q11EdgeS002G038082P05LogH4 q11EdgeS002G038082P05LogH5_exact hBridge32
theorem q11EdgeS002G038082P05LogH3_exact : hsum (q11EdgeS002G038082P05LogY ^ 2) 3 3 = q11EdgeS002G038082P05LogH3 := by
  have hBridge1 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt2 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge6 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge8 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogH3 = N3.frac (3175010662659690694722768401632265663810008995977279) (22128017425161216459650349181695630568740752257826853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P05LogH4 = N3.frac (62443528546611592000716404) (559422371110334336070294411) := rfl
  have hInt19 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559422371110334336070294411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3161145346451602351378621311670804366962964608260979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31720812458888789335225 : Int) * (62443528546611592000716404 : Int) * (3161145346451602351378621311670804366962964608260979 : Int) = (1980759458298334763449584280208756692434912530900 : Int) * 5650731021316508445154489 * 559422371110334336070294411 := rfl
  have hBridge23 : ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH4) = N3.frac (1980759458298334763449584280208756692434912530900) (3161145346451602351378621311670804366962964608260979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3161145346451602351378621311670804366962964608260979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22128017425161216459650349181695630568740752257826853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3161145346451602351378621311670804366962964608260979 + (1980759458298334763449584280208756692434912530900 : Int) * 7) * (22128017425161216459650349181695630568740752257826853 : Int) = (3175010662659690694722768401632265663810008995977279 : Int) * 7 * 3161145346451602351378621311670804366962964608260979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH4)) = N3.frac (3175010662659690694722768401632265663810008995977279) (22128017425161216459650349181695630568740752257826853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22128017425161216459650349181695630568740752257826853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22128017425161216459650349181695630568740752257826853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3175010662659690694722768401632265663810008995977279 : Int) * 22128017425161216459650349181695630568740752257826853 = (3175010662659690694722768401632265663810008995977279 : Int) * 22128017425161216459650349181695630568740752257826853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH4)) = q11EdgeS002G038082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 3 2 q11EdgeS002G038082P05LogH4 q11EdgeS002G038082P05LogH3 q11EdgeS002G038082P05LogH4_exact hBridge32
theorem q11EdgeS002G038082P05LogH2_exact : hsum (q11EdgeS002G038082P05LogY ^ 2) 2 4 = q11EdgeS002G038082P05LogH2 := by
  have hBridge1 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt2 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge6 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge8 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogH2 = N3.frac (17934720584788105357475738573486584986787601961580035406316858269334438493856) (89313910360421954403022313367455381048414050699653975478640085284166426923655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P05LogH3 = N3.frac (3175010662659690694722768401632265663810008995977279) (22128017425161216459650349181695630568740752257826853) := rfl
  have hInt19 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22128017425161216459650349181695630568740752257826853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17862782072084390880604462673491076209682810139930795095728017056833285384731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31720812458888789335225 : Int) * (3175010662659690694722768401632265663810008995977279 : Int) * (17862782072084390880604462673491076209682810139930795095728017056833285384731 : Int) = (14387702540742895374255179999101755420958364329848062117768242500230621825 : Int) * 5650731021316508445154489 * 22128017425161216459650349181695630568740752257826853 := rfl
  have hBridge23 : ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH3) = N3.frac (14387702540742895374255179999101755420958364329848062117768242500230621825) (17862782072084390880604462673491076209682810139930795095728017056833285384731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17862782072084390880604462673491076209682810139930795095728017056833285384731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89313910360421954403022313367455381048414050699653975478640085284166426923655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17862782072084390880604462673491076209682810139930795095728017056833285384731 + (14387702540742895374255179999101755420958364329848062117768242500230621825 : Int) * 5) * (89313910360421954403022313367455381048414050699653975478640085284166426923655 : Int) = (17934720584788105357475738573486584986787601961580035406316858269334438493856 : Int) * 5 * 17862782072084390880604462673491076209682810139930795095728017056833285384731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH3)) = N3.frac (17934720584788105357475738573486584986787601961580035406316858269334438493856) (89313910360421954403022313367455381048414050699653975478640085284166426923655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89313910360421954403022313367455381048414050699653975478640085284166426923655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89313910360421954403022313367455381048414050699653975478640085284166426923655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17934720584788105357475738573486584986787601961580035406316858269334438493856 : Int) * 89313910360421954403022313367455381048414050699653975478640085284166426923655 = (17934720584788105357475738573486584986787601961580035406316858269334438493856 : Int) * 89313910360421954403022313367455381048414050699653975478640085284166426923655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH3)) = q11EdgeS002G038082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 2 3 q11EdgeS002G038082P05LogH3 q11EdgeS002G038082P05LogH2 q11EdgeS002G038082P05LogH3_exact hBridge32
theorem q11EdgeS002G038082P05LogH1_exact : hsum (q11EdgeS002G038082P05LogY ^ 2) 1 5 = q11EdgeS002G038082P05LogH1 := by
  have hBridge1 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt2 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge6 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge8 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogH1 = N3.frac (33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673) (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P05LogH2 = N3.frac (17934720584788105357475738573486584986787601961580035406316858269334438493856) (89313910360421954403022313367455381048414050699653975478640085284166426923655) := rfl
  have hInt19 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89313910360421954403022313367455381048414050699653975478640085284166426923655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31720812458888789335225 : Int) * (17934720584788105357475738573486584986787601961580035406316858269334438493856 : Int) * (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) = (113780781634527153219926578996552507243112592276739128527296303068947299834250892170040184897375520 : Int) * 5650731021316508445154489 * 89313910360421954403022313367455381048414050699653975478640085284166426923655 := rfl
  have hBridge23 : ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH2) = N3.frac (113780781634527153219926578996552507243112592276739128527296303068947299834250892170040184897375520) (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 + (113780781634527153219926578996552507243112592276739128527296303068947299834250892170040184897375520 : Int) * 3) * (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) = (33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673 : Int) * 3 * 100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH2)) = N3.frac (33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673) (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673 : Int) * 100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 = (33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673 : Int) * 100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH2)) = q11EdgeS002G038082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 1 4 q11EdgeS002G038082P05LogH2 q11EdgeS002G038082P05LogH1 q11EdgeS002G038082P05LogH2_exact hBridge32
theorem q11EdgeS002G038082P05LogH0_exact : hsum (q11EdgeS002G038082P05LogY ^ 2) 0 6 = q11EdgeS002G038082P05LogH0 := by
  have hBridge1 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt2 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge6 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge8 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P05LogH0 = N3.frac (571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876) (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P05LogH1 = N3.frac (33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673) (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459) := rfl
  have hInt19 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31720812458888789335225 : Int) * (33759706375549076172783278667682940276686666563819558359794758496714025691161279841772224511262944673 : Int) * (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) = (1070885314605944429038930244101893591407838223879689218824314041957122692979254665333093453144071505306297979355091625006425 : Int) * 5650731021316508445154489 * 100937776781743647058690056266059163308330661914628457693802386580935235173981086848806552979096707459 := rfl
  have hBridge23 : ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH1) = N3.frac (1070885314605944429038930244101893591407838223879689218824314041957122692979254665333093453144071505306297979355091625006425) (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 + (1070885314605944429038930244101893591407838223879689218824314041957122692979254665333093453144071505306297979355091625006425 : Int) * 1) * (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) = (571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876 : Int) * 1 * 570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH1)) = N3.frac (571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876) (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876 : Int) * 570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 = (571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876 : Int) * 570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P05LogY ^ 2) * q11EdgeS002G038082P05LogH1)) = q11EdgeS002G038082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 0 5 q11EdgeS002G038082P05LogH1 q11EdgeS002G038082P05LogH0 q11EdgeS002G038082P05LogH1_exact hBridge32
theorem q11EdgeS002G038082P05LogP0_exact : (q11EdgeS002G038082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P05LogP0 := by
  have hBridge1 : q11EdgeS002G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P05LogP1_exact : (q11EdgeS002G038082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P05LogP1 := by
  have hBridge1 : q11EdgeS002G038082P05LogP1 = N3.frac (31720812458888789335225) (5650731021316508445154489) := rfl
  have hBridge2 : q11EdgeS002G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt4 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge8 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge10 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31720812458888789335225 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 1 * 5650731021316508445154489 := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogP0 * (q11EdgeS002G038082P05LogY ^ 2)) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31720812458888789335225 : Int) * 5650731021316508445154489 = (31720812458888789335225 : Int) * 5650731021316508445154489 := rfl
  have hBridge19 : (q11EdgeS002G038082P05LogP0 * (q11EdgeS002G038082P05LogY ^ 2)) = q11EdgeS002G038082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 0 q11EdgeS002G038082P05LogP0 q11EdgeS002G038082P05LogP1 q11EdgeS002G038082P05LogP0_exact hBridge19
theorem q11EdgeS002G038082P05LogP2_exact : (q11EdgeS002G038082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P05LogP2 := by
  have hBridge1 : q11EdgeS002G038082P05LogP2 = N3.frac (1006209943051994241399475382948509697425800625) (31930761075268710619986073855260650171343076851121) := rfl
  have hBridge2 : q11EdgeS002G038082P05LogP1 = N3.frac (31720812458888789335225) (5650731021316508445154489) := rfl
  have hBridge3 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt4 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge8 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge10 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge9.trans hBridge8
  have hInt11 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31930761075268710619986073855260650171343076851121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31720812458888789335225 : Int) * (31720812458888789335225 : Int) * (31930761075268710619986073855260650171343076851121 : Int) = (1006209943051994241399475382948509697425800625 : Int) * 5650731021316508445154489 * 5650731021316508445154489 := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogP1 * (q11EdgeS002G038082P05LogY ^ 2)) = N3.frac (1006209943051994241399475382948509697425800625) (31930761075268710619986073855260650171343076851121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31930761075268710619986073855260650171343076851121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31930761075268710619986073855260650171343076851121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006209943051994241399475382948509697425800625 : Int) * 31930761075268710619986073855260650171343076851121 = (1006209943051994241399475382948509697425800625 : Int) * 31930761075268710619986073855260650171343076851121 := rfl
  have hBridge19 : (q11EdgeS002G038082P05LogP1 * (q11EdgeS002G038082P05LogY ^ 2)) = q11EdgeS002G038082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 1 q11EdgeS002G038082P05LogP1 q11EdgeS002G038082P05LogP2 q11EdgeS002G038082P05LogP1_exact hBridge19
theorem q11EdgeS002G038082P05LogP3_exact : (q11EdgeS002G038082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P05LogP3 := by
  have hBridge1 : q11EdgeS002G038082P05LogP3 = N3.frac (31917796897821478140710705151521375081912705230503729481257139515625) (180432142142266574551560229025162385956392021615462576724525424816497832169) := rfl
  have hBridge2 : q11EdgeS002G038082P05LogP2 = N3.frac (1006209943051994241399475382948509697425800625) (31930761075268710619986073855260650171343076851121) := rfl
  have hBridge3 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt4 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge8 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge10 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge9.trans hBridge8
  have hInt11 : (31930761075268710619986073855260650171343076851121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180432142142266574551560229025162385956392021615462576724525424816497832169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1006209943051994241399475382948509697425800625 : Int) * (31720812458888789335225 : Int) * (180432142142266574551560229025162385956392021615462576724525424816497832169 : Int) = (31917796897821478140710705151521375081912705230503729481257139515625 : Int) * 31930761075268710619986073855260650171343076851121 * 5650731021316508445154489 := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogP2 * (q11EdgeS002G038082P05LogY ^ 2)) = N3.frac (31917796897821478140710705151521375081912705230503729481257139515625) (180432142142266574551560229025162385956392021615462576724525424816497832169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180432142142266574551560229025162385956392021615462576724525424816497832169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180432142142266574551560229025162385956392021615462576724525424816497832169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31917796897821478140710705151521375081912705230503729481257139515625 : Int) * 180432142142266574551560229025162385956392021615462576724525424816497832169 = (31917796897821478140710705151521375081912705230503729481257139515625 : Int) * 180432142142266574551560229025162385956392021615462576724525424816497832169 := rfl
  have hBridge19 : (q11EdgeS002G038082P05LogP2 * (q11EdgeS002G038082P05LogY ^ 2)) = q11EdgeS002G038082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 2 q11EdgeS002G038082P05LogP2 q11EdgeS002G038082P05LogP3 q11EdgeS002G038082P05LogP2_exact hBridge19
theorem q11EdgeS002G038082P05LogP4_exact : (q11EdgeS002G038082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P05LogP4 := by
  have hBridge1 : q11EdgeS002G038082P05LogP4 = N3.frac (1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625) (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641) := rfl
  have hBridge2 : q11EdgeS002G038082P05LogP3 = N3.frac (31917796897821478140710705151521375081912705230503729481257139515625) (180432142142266574551560229025162385956392021615462576724525424816497832169) := rfl
  have hBridge3 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt4 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge8 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge10 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge9.trans hBridge8
  have hInt11 : (180432142142266574551560229025162385956392021615462576724525424816497832169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31917796897821478140710705151521375081912705230503729481257139515625 : Int) * (31720812458888789335225 : Int) * (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 : Int) = (1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625 : Int) * 180432142142266574551560229025162385956392021615462576724525424816497832169 * 5650731021316508445154489 := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogP3 * (q11EdgeS002G038082P05LogY ^ 2)) = N3.frac (1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625) (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625 : Int) * 1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 = (1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625 : Int) * 1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 := rfl
  have hBridge19 : (q11EdgeS002G038082P05LogP3 * (q11EdgeS002G038082P05LogY ^ 2)) = q11EdgeS002G038082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 3 q11EdgeS002G038082P05LogP3 q11EdgeS002G038082P05LogP4 q11EdgeS002G038082P05LogP3_exact hBridge19
theorem q11EdgeS002G038082P05LogP5_exact : (q11EdgeS002G038082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P05LogP5 := by
  have hBridge1 : q11EdgeS002G038082P05LogP5 = N3.frac (32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625) (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449) := rfl
  have hBridge2 : q11EdgeS002G038082P05LogP4 = N3.frac (1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625) (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641) := rfl
  have hBridge3 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt4 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge8 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge10 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge9.trans hBridge8
  have hInt11 : (1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1012458449496697494352492131751753148992288976400675536947824138766211352783627422250390625 : Int) * (31720812458888789335225 : Int) * (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 : Int) = (32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625 : Int) * 1019573502845895424835253093596557205134653150652812703977801884655911466403849362109157100798956641 * 5650731021316508445154489 := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogP4 * (q11EdgeS002G038082P05LogY ^ 2)) = N3.frac (32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625) (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625 : Int) * 5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 = (32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625 : Int) * 5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 := rfl
  have hBridge19 : (q11EdgeS002G038082P05LogP4 * (q11EdgeS002G038082P05LogY ^ 2)) = q11EdgeS002G038082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 4 q11EdgeS002G038082P05LogP4 q11EdgeS002G038082P05LogP5 q11EdgeS002G038082P05LogP4_exact hBridge19
theorem q11EdgeS002G038082P05LogP6_exact : (q11EdgeS002G038082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P05LogP6 := by
  have hBridge1 : q11EdgeS002G038082P05LogP6 = N3.frac (1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625) (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561) := rfl
  have hBridge2 : q11EdgeS002G038082P05LogP5 = N3.frac (32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625) (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449) := rfl
  have hBridge3 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hInt4 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge8 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge10 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge9.trans hBridge8
  have hInt11 : (5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32116004598902067980985021058056463325497014104567773470016631360693134370644150854083025502752411307090322265625 : Int) * (31720812458888789335225 : Int) * (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 : Int) = (1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625 : Int) * 5761335621043636683745008796800662133978504233996588757661775119420884605093169437929035227795763694070128056410663257511449 * 5650731021316508445154489 := rfl
  have hBridge15 : (q11EdgeS002G038082P05LogP5 * (q11EdgeS002G038082P05LogY ^ 2)) = N3.frac (1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625) (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625 : Int) * 32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 = (1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625 : Int) * 32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 := rfl
  have hBridge19 : (q11EdgeS002G038082P05LogP5 * (q11EdgeS002G038082P05LogY ^ 2)) = q11EdgeS002G038082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05LogY ^ 2) 5 q11EdgeS002G038082P05LogP5 q11EdgeS002G038082P05LogP6 q11EdgeS002G038082P05LogP5_exact hBridge19
def q11EdgeS002G038082P05LogPositive : QI := ⟨((927191916381 : Rat) / 1099511627776), ((927191916383 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P05LogPositive_exact : logPos q11EdgeS002G038082P05LogArgument q11EdgeS002G038082P05LogK = q11EdgeS002G038082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P05LogArgument q11EdgeS002G038082P05LogK q11EdgeS002G038082P05LogDown q11EdgeS002G038082P05LogUp q11EdgeS002G038082P05LogY q11EdgeS002G038082P05LogH0 q11EdgeS002G038082P05LogP6 q11EdgeS002G038082P05LogPositive
    q11EdgeS002G038082P05LogDown_exact q11EdgeS002G038082P05LogUp_exact q11EdgeS002G038082P05LogY_exact q11EdgeS002G038082P05LogH0_exact q11EdgeS002G038082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P05LogDown = N3.frac (1277615003541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P05LogUp = N3.frac (638807501771) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082P05LogY = N3.frac (178103375765) (2377126631317) := rfl
  have hBridge7 : q11EdgeS002G038082P05LogH0 = N3.frac (571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876) (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451) := rfl
  have hBridge8 : q11EdgeS002G038082P05LogP6 = N3.frac (1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625) (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277615003541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277615003540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377126631317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377126631316 rfl
  have hInt15 : (0 : Int) * 2377126631317 ≤ (178103375765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178103375765 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G038082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178103375765 : Int) * (571443111797925976119794801127367444855279757389541976227340050864624698597203029020307581004924677218248975564010754118639876 : Int) * (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 : Int) = (101775947268866914872518230119880969656287806674547630073258642145576465839957519455600040915598276102123132210203310151293139225941005140 : Int) * 2377126631317 * 570372226483320031690755870883265551263871919165662287008515736822667575904223774354974487551780605712942677584655662493633451 := rfl
  have hBridge21 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0) = N3.frac (101775947268866914872518230119880969656287806674547630073258642145576465839957519455600040915598276102123132210203310151293139225941005140) (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (101775947268866914872518230119880969656287806674547630073258642145576465839957519455600040915598276102123132210203310151293139225941005140 : Int) * (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 : Int) = (203551894537733829745036460239761939312575613349095260146517284291152931679915038911200081831196552204246264420406620302586278451882010280 : Int) * 1 * 1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) = N3.frac (203551894537733829745036460239761939312575613349095260146517284291152931679915038911200081831196552204246264420406620302586278451882010280) (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77389159149699027419625550393737988097846066931174791685567153861158852154331259028159020186226367480986969066551453332858232184741871896102307882914734728516837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178103375765 : Int) * (1018745758810582373510733774855487237929718424219558227351746689551842741516161307989534589126675470093038795308066866011745859619140625 : Int) * (77389159149699027419625550393737988097846066931174791685567153861158852154331259028159020186226367480986969066551453332858232184741871896102307882914734728516837 : Int) = (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125 : Int) * 2377126631317 * 32555757918047089582921181364675886972234173233229222432043625676835481472831310601421424538984004972063703025506704473823467449319839248676491244561 := rfl
  have hBridge31 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) = N3.frac (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125) (77389159149699027419625550393737988097846066931174791685567153861158852154331259028159020186226367480986969066551453332858232184741871896102307882914734728516837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377126631317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178103375765 : Int) * (178103375765 : Int) * (5650731021316508445154489 : Int) = (31720812458888789335225 : Int) * 2377126631317 * 2377126631317 := rfl
  have hBridge36 : (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) = N3.frac (31720812458888789335225) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G038082P05LogY ^ 2) = (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogY) := pow_two q11EdgeS002G038082P05LogY
  have hBridge38 : (q11EdgeS002G038082P05LogY ^ 2) = N3.frac (31720812458888789335225) (5650731021316508445154489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5650731021316508445154489 - (31720812458888789335225 : Int) * 1) * (5650731021316508445154489 : Int) = (5619010208857619655819264 : Int) * 1 * 5650731021316508445154489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2)) = N3.frac (5619010208857619655819264) (5650731021316508445154489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77389159149699027419625550393737988097846066931174791685567153861158852154331259028159020186226367480986969066551453332858232184741871896102307882914734728516837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5650731021316508445154489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76954729162768456884591523223714855980151830926900051769956019876094367862977624593292910344297733282556977514336653954636936113051418700894136262836896674086912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5619010208857619655819264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125 : Int) * 5650731021316508445154489 * (76954729162768456884591523223714855980151830926900051769956019876094367862977624593292910344297733282556977514336653954636936113051418700894136262836896674086912 : Int) = (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125 : Int) * 77389159149699027419625550393737988097846066931174791685567153861158852154331259028159020186226367480986969066551453332858232184741871896102307882914734728516837 * (5619010208857619655819264 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))) = N3.frac (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125) (76954729162768456884591523223714855980151830926900051769956019876094367862977624593292910344297733282556977514336653954636936113051418700894136262836896674086912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76954729162768456884591523223714855980151830926900051769956019876094367862977624593292910344297733282556977514336653954636936113051418700894136262836896674086912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125 : Int) * (38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 : Int) = (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125 : Int) * 1 * 76954729162768456884591523223714855980151830926900051769956019876094367862977624593292910344297733282556977514336653954636936113051418700894136262836896674086912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2)))) = N3.frac (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125) (38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G038082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G038082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G038082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((638807501771 : Int) * 1099511627776 - (1277615003541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G038082P05LogUp - q11EdgeS002G038082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277615003541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277615003541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277615003541 : Int) = (1 : Int) * 1099511627776 * (1277615003541 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G038082P05LogUp - q11EdgeS002G038082P05LogDown) / q11EdgeS002G038082P05LogDown) = N3.frac (1) (1277615003541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((203551894537733829745036460239761939312575613349095260146517284291152931679915038911200081831196552204246264420406620302586278451882010280 : Int) * 38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 - (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125 : Int) * 1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967) * (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) = (190626695573300001788580601822295936991394835265793346842584511642066156795858052132611879935452122596246821776253736439790284583384140096651259923270601297219195 : Int) * 1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 * 38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) = N3.frac (190626695573300001788580601822295936991394835265793346842584511642066156795858052132611879935452122596246821776253736439790284583384140096651259923270601297219195) (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G038082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((190626695573300001788580601822295936991394835265793346842584511642066156795858052132611879935452122596246821776253736439790284583384140096651259923270601297219195 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048) * (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 : Int) = (510574545453595201626001299723947169292858097549461006702615440397604870274364491584918586645914546830758160434211108189046435541399975360473893812212275674697089921180216505783 : Int) * 1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) + ((q11EdgeS002G038082P05LogK : Rat) * L2.lo)) = N3.frac (510574545453595201626001299723947169292858097549461006702615440397604870274364491584918586645914546830758160434211108189046435541399975360473893812212275674697089921180216505783) (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((203551894537733829745036460239761939312575613349095260146517284291152931679915038911200081831196552204246264420406620302586278451882010280 : Int) * 38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 + (181442058690441211927867799763963752109158601169419655828325441478346647240440643257213975614693164435188508071475551973035879739430742520751953125 : Int) * 1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967) * (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) = (190626695573311976964454170942283176266179256873432551310261693339350826274995623011329749017907098718637391525106458881323001969814360464714062352276970926125445 : Int) * 1355847009337071520423072187242177645224240826972422521575823026765449907714929860964183638155442581863461232273934561072899789335015384967 * 38477364581384228442295761611857427990075915463450025884978009938047183931488812296646455172148866641278488757168326977318468056525709350447068131418448337043456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) = N3.frac (190626695573311976964454170942283176266179256873432551310261693339350826274995623011329749017907098718637391525106458881323001969814360464714062352276970926125445) (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277615003541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((190626695573311976964454170942283176266179256873432551310261693339350826274995623011329749017907098718637391525106458881323001969814360464714062352276970926125445 : Int) * 1277615003541 + (1 : Int) * 1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048) * (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) = (190626695574305823332621787594337378485366856475448193753060549774390743379506145040788836692578031327186242495305391144572991713268605886295575852623017226154373 : Int) * 1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 * 1277615003541 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) + ((q11EdgeS002G038082P05LogUp - q11EdgeS002G038082P05LogDown) / q11EdgeS002G038082P05LogDown)) = N3.frac (190626695574305823332621787594337378485366856475448193753060549774390743379506145040788836692578031327186242495305391144572991713268605886295575852623017226154373) (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G038082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((190626695574305823332621787594337378485366856475448193753060549774390743379506145040788836692578031327186242495305391144572991713268605886295575852623017226154373 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048) * (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 : Int) = (510574545454074814713326843510581195358955252807089515286708793355625289127100186105932091545351993204091497140245085365686420272535830358059107175486737581845418343887206173257 : Int) * 1269753031185679538595760133191295123672505210293850854204274327955557069739130805789333020680912599162190128986554790251509445865348408564753248336808795122434048 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) + ((q11EdgeS002G038082P05LogUp - q11EdgeS002G038082P05LogDown) / q11EdgeS002G038082P05LogDown)) + ((q11EdgeS002G038082P05LogK : Rat) * L2.hi)) = N3.frac (510574545454074814713326843510581195358955252807089515286708793355625289127100186105932091545351993204091497140245085365686420272535830358059107175486737581845418343887206173257) (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (927191916381 : Int) * 605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 ≤ (510574545453595201626001299723947169292858097549461006702615440397604870274364491584918586645914546830758160434211108189046435541399975360473893812212275674697089921180216505783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475909213781466132181893782221123188641359622010635504674869237633874577167373911836602341922737999608307529039116568998046570145552284994019488571071409623103389321569247428608 rfl
  have hInt114 : (510574545453595201626001299723947169292858097549461006702615440397604870274364491584918586645914546830758160434211108189046435541399975360473893812212275674697089921180216505783 : Int) * 1099511627776 < ((927191916381 : Int)+1) * 605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129556213228917253760450946816779225524378107202054302360707739121056429139813552776994107300261858848394764827305507347163241000873157017219204826836226600896610678430752571391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) + ((q11EdgeS002G038082P05LogK : Rat) * L2.lo))) = N3.frac (927191916381) 1099511627776 := root129_rdn_cert (927191916381 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((927191916383 : Int)-1) * 605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 < (510574545454074814713326843510581195358955252807089515286708793355625289127100186105932091545351993204091497140245085365686420272535830358059107175486737581845418343887206173257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397783953119064229505889885106117719153740007597617189654027588295685484357629856482423741332182981848513481823356786711806396791549337304952024152327727727112198898719949586431 rfl
  have hInt118 : (510574545454074814713326843510581195358955252807089515286708793355625289127100186105932091545351993204091497140245085365686420272535830358059107175486737581845418343887206173257 : Int) * 1099511627776 ≤ (927191916383 : Int) * 605465427010383385942344729037902414165737729212689807035576976754931006307187464613596449222999858456702293866422076345209811146425442011238693397907636224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207681473891319156436454843931784695011997721615072617381549388459245521949557608131172707890816876608188812043065289633403414354876104706286669245579908496887801101280050413568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) + ((q11EdgeS002G038082P05LogUp - q11EdgeS002G038082P05LogDown) / q11EdgeS002G038082P05LogDown)) + ((q11EdgeS002G038082P05LogK : Rat) * L2.hi))) = N3.frac (927191916383) 1099511627776 := root129_rup_cert (927191916383 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G038082P05LogPositive.lo = N3.frac (927191916381) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G038082P05LogPositive.hi = N3.frac (927191916383) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (927191916381 : Int) * 1099511627776 = (927191916381 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) + ((q11EdgeS002G038082P05LogK : Rat) * L2.lo))) = q11EdgeS002G038082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (927191916383 : Int) * 1099511627776 = (927191916383 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P05LogY * q11EdgeS002G038082P05LogP6) / ((1 : Rat) - (q11EdgeS002G038082P05LogY ^ 2))))) + ((q11EdgeS002G038082P05LogUp - q11EdgeS002G038082P05LogDown) / q11EdgeS002G038082P05LogDown)) + ((q11EdgeS002G038082P05LogK : Rat) * L2.hi))) = q11EdgeS002G038082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G038082P05LogValue : QI := ⟨((927191916381 : Rat) / 1099511627776), ((927191916383 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P05LogValue_exact : logI q11EdgeS002G038082P05LogArgument = q11EdgeS002G038082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P05LogArgument q11EdgeS002G038082P05LogK q11EdgeS002G038082P05LogPositive q11EdgeS002G038082P05LogValue q11EdgeS002G038082P05LogK_exact q11EdgeS002G038082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P05LogArgument = N3.frac (922943796999771812401541215398665916174089) (397141327306012924672599131803128006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397141327306012924672599131803128006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397141327306012924672599131803128006249999 rfl
  have hInt7 : (0 : Int) * 397141327306012924672599131803128006250000 < (922943796999771812401541215398665916174089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 922943796999771812401541215398665916174088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P05LogPositive.lo = N3.frac (927191916381) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082P05LogPositive.hi = N3.frac (927191916383) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082P05LogValue.lo = N3.frac (927191916381) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082P05LogValue.hi = N3.frac (927191916383) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (927191916381 : Int) * 1099511627776 = (927191916381 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082P05LogPositive.lo = q11EdgeS002G038082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (927191916383 : Int) * 1099511627776 = (927191916383 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082P05LogPositive.hi = q11EdgeS002G038082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P05AtanMagnitude : Rat := ((951802673684494990717 : Rat) / 130443349262500000000)
def q11EdgeS002G038082P05AtanReduced : Rat := ((130443349262500000000 : Rat) / 951802673684494990717)
def q11EdgeS002G038082P05AtanRatio : Rat := ((-25295839802029117101 : Rat) / 231626708470616468404)
def q11EdgeS002G038082P05AtanDown : Rat := ((-60038564163 : Rat) / 549755813888)
def q11EdgeS002G038082P05AtanUp : Rat := ((-120077128325 : Rat) / 1099511627776)
def q11EdgeS002G038082P05AtanIndex : Nat := 1
theorem q11EdgeS002G038082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P05AtanArgument = q11EdgeS002G038082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P05AtanArgument = N3.frac (951802673684494990717) (130443349262500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt5 : (0 : Int) * 130443349262500000000 ≤ (951802673684494990717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951802673684494990717 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P05AtanMagnitude = N3.frac (951802673684494990717) (130443349262500000000) := rfl
  have hInt8 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (951802673684494990717 : Int) * 130443349262500000000 = (951802673684494990717 : Int) * 130443349262500000000 := rfl
  have hBridge11 : q11EdgeS002G038082P05AtanArgument = q11EdgeS002G038082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P05AtanMagnitude = q11EdgeS002G038082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P05AtanMagnitude = N3.frac (951802673684494990717) (130443349262500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt5 : (1 : Int) * 130443349262500000000 < (951802673684494990717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821359324421994990716 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 130443349262500000000 * (951802673684494990717 : Int) = (130443349262500000000 : Int) * 1 * (951802673684494990717 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P05AtanMagnitude) = N3.frac (130443349262500000000) (951802673684494990717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P05AtanReduced = N3.frac (130443349262500000000) (951802673684494990717) := rfl
  have hInt14 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (130443349262500000000 : Int) * 951802673684494990717 = (130443349262500000000 : Int) * 951802673684494990717 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P05AtanMagnitude) = q11EdgeS002G038082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P05AtanIndex_exact : atIdx q11EdgeS002G038082P05AtanReduced = q11EdgeS002G038082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P05AtanReduced = N3.frac (130443349262500000000) (951802673684494990717) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (951802673684494990717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951802673684494990716 rfl
  have hInt12 : (1 : Int) * 951802673684494990717 ≤ (130443349262500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91744120415505009283 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G038082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (951802673684494990717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951802673684494990716 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (130443349262500000000 : Int) * 8 < (3 : Int) * 951802673684494990717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1811861226953484972150 rfl
  have hBridge25 : q11EdgeS002G038082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G038082P05AtanIndex]
theorem q11EdgeS002G038082P05AtanRatio_exact : (q11EdgeS002G038082P05AtanReduced - (q11EdgeS002G038082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P05AtanReduced * ((q11EdgeS002G038082P05AtanIndex : Rat) / 4)) = q11EdgeS002G038082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P05AtanReduced = N3.frac (130443349262500000000) (951802673684494990717) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G038082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G038082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3807210694737979962868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((130443349262500000000 : Int) * 4 - (1 : Int) * 951802673684494990717) * (3807210694737979962868 : Int) = (-430029276634494990717 : Int) * 951802673684494990717 * 4 := rfl
  have hBridge16 : (q11EdgeS002G038082P05AtanReduced - ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-430029276634494990717) (3807210694737979962868) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130443349262500000000 : Int) * (1 : Int) * (951802673684494990717 : Int) = (32610837315625000000 : Int) * 951802673684494990717 * 4 := rfl
  have hBridge22 : (q11EdgeS002G038082P05AtanReduced * ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (32610837315625000000) (951802673684494990717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 951802673684494990717 + (32610837315625000000 : Int) * 1) * (951802673684494990717 : Int) = (984413511000119990717 : Int) * 1 * 951802673684494990717 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P05AtanReduced * ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (984413511000119990717) (951802673684494990717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3807210694737979962868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (951802673684494990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231626708470616468404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (984413511000119990717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-430029276634494990717 : Int) * 951802673684494990717 * (231626708470616468404 : Int) = (-25295839802029117101 : Int) * 3807210694737979962868 * (984413511000119990717 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P05AtanReduced - ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P05AtanReduced * ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-25295839802029117101) (231626708470616468404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P05AtanRatio = N3.frac (-25295839802029117101) (231626708470616468404) := rfl
  have hInt35 : (231626708470616468404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (231626708470616468404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-25295839802029117101 : Int) * 231626708470616468404 = (-25295839802029117101 : Int) * 231626708470616468404 := rfl
  have hBridge38 : ((q11EdgeS002G038082P05AtanReduced - ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P05AtanReduced * ((q11EdgeS002G038082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P05AtanDown_exact : rdn q11EdgeS002G038082P05AtanRatio = q11EdgeS002G038082P05AtanDown := by
  have hBridge1 : q11EdgeS002G038082P05AtanRatio = N3.frac (-25295839802029117101) (231626708470616468404) := rfl
  have hInt2 : 0 < (231626708470616468404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120077128326 : Int) * 231626708470616468404 ≤ (-25295839802029117101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65240745407404214328 rfl
  have hInt4 : (-25295839802029117101 : Int) * 1099511627776 < ((-120077128326 : Int)+1) * 231626708470616468404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166385963063212254075 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P05AtanRatio) = N3.frac (-120077128326) 1099511627776 := root129_rdn_cert (-120077128326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120077128326 : Int) * 549755813888 = (-60038564163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P05AtanRatio) = q11EdgeS002G038082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P05AtanUp_exact : rup q11EdgeS002G038082P05AtanRatio = q11EdgeS002G038082P05AtanUp := by
  have hBridge1 : q11EdgeS002G038082P05AtanRatio = N3.frac (-25295839802029117101) (231626708470616468404) := rfl
  have hInt2 : 0 < (231626708470616468404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120077128325 : Int)-1) * 231626708470616468404 < (-25295839802029117101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65240745407404214327 rfl
  have hInt4 : (-25295839802029117101 : Int) * 1099511627776 ≤ (-120077128325 : Int) * 231626708470616468404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166385963063212254076 rfl
  have hBridge5 : (rup q11EdgeS002G038082P05AtanRatio) = N3.frac (-120077128325) 1099511627776 := root129_rup_cert (-120077128325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P05AtanUp = N3.frac (-120077128325) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120077128325 : Int) * 1099511627776 = (-120077128325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P05AtanRatio) = q11EdgeS002G038082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P05AtanH0 : Rat := ((967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G038082P05AtanH1 : Rat := ((3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G038082P05AtanH2 : Rat := ((2107794884469794413502443091412384745968799164704507894304167373820129493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G038082P05AtanH3 : Rat := ((995552630358282573698674572402190957969600213815 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G038082P05AtanH4 : Rat := ((3292104341259438219426863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G038082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P05AtanP1 : Rat := ((3604629186754667890569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G038082P05AtanP2 : Rat := ((12993351574003618404733666718723864159143761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G038082P05AtanP3 : Rat := ((46836214317418146995084442210582474569624968090990071027087090009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G038082P05AtanP4 : Rat := ((168827185125662307885683128113897087908863208427360474451112532966985700151744665225121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G038082P05AtanP5 : Rat := ((608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G038082P05AtanP6 : Rat := ((2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G038082P05AtanH6_exact : hsum (-q11EdgeS002G038082P05AtanDown ^ 2) 6 0 = q11EdgeS002G038082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge8 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (-3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P05AtanH5_exact : hsum (-q11EdgeS002G038082P05AtanDown ^ 2) 5 1 = q11EdgeS002G038082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge8 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (-3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3604629186754667890569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH6)) = q11EdgeS002G038082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P05AtanDown ^ 2) 5 0 q11EdgeS002G038082P05AtanH6 q11EdgeS002G038082P05AtanH5 q11EdgeS002G038082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_41e326f059e9bef6 : q11EdgeS002G038082P05AtanH4 = N3.frac (3292104341259438219426863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanH4_exact : hsum (-q11EdgeS002G038082P05AtanDown ^ 2) 4 2 = q11EdgeS002G038082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge8 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (-3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P05AtanH4 = N3.frac (3292104341259438219426863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_41e326f059e9bef6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3604629186754667890569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3604629186754667890569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH5) = N3.frac (-3604629186754667890569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3604629186754667890569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3292104341259438219426863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH5)) = N3.frac (3292104341259438219426863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3292104341259438219426863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3292104341259438219426863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH5)) = q11EdgeS002G038082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P05AtanDown ^ 2) 4 1 q11EdgeS002G038082P05AtanH5 q11EdgeS002G038082P05AtanH4 q11EdgeS002G038082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cfba6ab178b5c02a : q11EdgeS002G038082P05AtanH3 = N3.frac (995552630358282573698674572402190957969600213815) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanH3_exact : hsum (-q11EdgeS002G038082P05AtanDown ^ 2) 3 3 = q11EdgeS002G038082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge8 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (-3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P05AtanH3 = N3.frac (995552630358282573698674572402190957969600213815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cfba6ab178b5c02a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P05AtanH4 = N3.frac (3292104341259438219426863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_41e326f059e9bef6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3604629186754667890569 : Int) * (3292104341259438219426863 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1318535043816168938051250012893374006264772783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH4) = N3.frac (-1318535043816168938051250012893374006264772783) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1318535043816168938051250012893374006264772783 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995552630358282573698674572402190957969600213815 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH4)) = N3.frac (995552630358282573698674572402190957969600213815) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995552630358282573698674572402190957969600213815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995552630358282573698674572402190957969600213815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH4)) = q11EdgeS002G038082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P05AtanDown ^ 2) 3 2 q11EdgeS002G038082P05AtanH4 q11EdgeS002G038082P05AtanH3 q11EdgeS002G038082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fcdff23e712fd195 : q11EdgeS002G038082P05AtanH2 = N3.frac (2107794884469794413502443091412384745968799164704507894304167373820129493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanH2_exact : hsum (-q11EdgeS002G038082P05AtanDown ^ 2) 2 4 = q11EdgeS002G038082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge8 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (-3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P05AtanH2 = N3.frac (2107794884469794413502443091412384745968799164704507894304167373820129493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcdff23e712fd195
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P05AtanH3 = N3.frac (995552630358282573698674572402190957969600213815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cfba6ab178b5c02a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3604629186754667890569 : Int) * (995552630358282573698674572402190957969600213815 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3588598068339846605492342833787818677228479744794232937178017422010735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH3) = N3.frac (-3588598068339846605492342833787818677228479744794232937178017422010735) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3588598068339846605492342833787818677228479744794232937178017422010735 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2107794884469794413502443091412384745968799164704507894304167373820129493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH3)) = N3.frac (2107794884469794413502443091412384745968799164704507894304167373820129493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2107794884469794413502443091412384745968799164704507894304167373820129493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2107794884469794413502443091412384745968799164704507894304167373820129493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH3)) = q11EdgeS002G038082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P05AtanDown ^ 2) 2 3 q11EdgeS002G038082P05AtanH3 q11EdgeS002G038082P05AtanH2 q11EdgeS002G038082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa52e71d9dd2d1c8 : q11EdgeS002G038082P05AtanH1 = N3.frac (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanH1_exact : hsum (-q11EdgeS002G038082P05AtanDown ^ 2) 1 5 = q11EdgeS002G038082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge8 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (-3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P05AtanH1 = N3.frac (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa52e71d9dd2d1c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P05AtanH2 = N3.frac (2107794884469794413502443091412384745968799164704507894304167373820129493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcdff23e712fd195
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3604629186754667890569 : Int) * (2107794884469794413502443091412384745968799164704507894304167373820129493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7597818960252004197545607657644137276104480949588396813493765047900745086833932297712733451517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH2) = N3.frac (-7597818960252004197545607657644137276104480949588396813493765047900745086833932297712733451517) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7597818960252004197545607657644137276104480949588396813493765047900745086833932297712733451517 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH2)) = N3.frac (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH2)) = q11EdgeS002G038082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P05AtanDown ^ 2) 1 4 q11EdgeS002G038082P05AtanH2 q11EdgeS002G038082P05AtanH1 q11EdgeS002G038082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a6068e34f757c10 : q11EdgeS002G038082P05AtanH0 = N3.frac (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanH0_exact : hsum (-q11EdgeS002G038082P05AtanDown ^ 2) 0 6 = q11EdgeS002G038082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge8 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (-3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P05AtanH0 = N3.frac (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8a6068e34f757c10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P05AtanH1 = N3.frac (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa52e71d9dd2d1c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3604629186754667890569 : Int) * (3189530796359675166009251289821120573023410155226669639362686747870182899214289655289832125702409 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3832358600203648044956653702347870832524525343655409765375546239179053131736482213905957623668886664842346749157226907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH1) = N3.frac (-3832358600203648044956653702347870832524525343655409765375546239179053131736482213905957623668886664842346749157226907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3832358600203648044956653702347870832524525343655409765375546239179053131736482213905957623668886664842346749157226907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH1)) = N3.frac (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P05AtanDown ^ 2)) * q11EdgeS002G038082P05AtanH1)) = q11EdgeS002G038082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P05AtanDown ^ 2) 0 5 q11EdgeS002G038082P05AtanH1 q11EdgeS002G038082P05AtanH0 q11EdgeS002G038082P05AtanH1_exact hBridge33
theorem q11EdgeS002G038082P05AtanP0_exact : (q11EdgeS002G038082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5fb7fa3b36faaaa7 : q11EdgeS002G038082P05AtanP1 = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanP1_exact : (q11EdgeS002G038082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P05AtanP1 = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5fb7fa3b36faaaa7
  have hBridge2 : q11EdgeS002G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge10 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3604629186754667890569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05AtanP0 * (q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3604629186754667890569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3604629186754667890569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P05AtanP0 * (q11EdgeS002G038082P05AtanDown ^ 2)) = q11EdgeS002G038082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05AtanDown ^ 2) 0 q11EdgeS002G038082P05AtanP0 q11EdgeS002G038082P05AtanP1 q11EdgeS002G038082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2f19dd0f327e850 : q11EdgeS002G038082P05AtanP2 = N3.frac (12993351574003618404733666718723864159143761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanP2_exact : (q11EdgeS002G038082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P05AtanP2 = N3.frac (12993351574003618404733666718723864159143761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2f19dd0f327e850
  have hBridge2 : q11EdgeS002G038082P05AtanP1 = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5fb7fa3b36faaaa7
  have hBridge3 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge10 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3604629186754667890569 : Int) * (3604629186754667890569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12993351574003618404733666718723864159143761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05AtanP1 * (q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (12993351574003618404733666718723864159143761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12993351574003618404733666718723864159143761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12993351574003618404733666718723864159143761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P05AtanP1 * (q11EdgeS002G038082P05AtanDown ^ 2)) = q11EdgeS002G038082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05AtanDown ^ 2) 1 q11EdgeS002G038082P05AtanP1 q11EdgeS002G038082P05AtanP2 q11EdgeS002G038082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_823e2571fb901a32 : q11EdgeS002G038082P05AtanP3 = N3.frac (46836214317418146995084442210582474569624968090990071027087090009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanP3_exact : (q11EdgeS002G038082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P05AtanP3 = N3.frac (46836214317418146995084442210582474569624968090990071027087090009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_823e2571fb901a32
  have hBridge2 : q11EdgeS002G038082P05AtanP2 = N3.frac (12993351574003618404733666718723864159143761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2f19dd0f327e850
  have hBridge3 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge10 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12993351574003618404733666718723864159143761 : Int) * (3604629186754667890569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (46836214317418146995084442210582474569624968090990071027087090009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05AtanP2 * (q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (46836214317418146995084442210582474569624968090990071027087090009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46836214317418146995084442210582474569624968090990071027087090009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (46836214317418146995084442210582474569624968090990071027087090009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P05AtanP2 * (q11EdgeS002G038082P05AtanDown ^ 2)) = q11EdgeS002G038082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05AtanDown ^ 2) 2 q11EdgeS002G038082P05AtanP2 q11EdgeS002G038082P05AtanP3 q11EdgeS002G038082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9316d02a470a6968 : q11EdgeS002G038082P05AtanP4 = N3.frac (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanP4_exact : (q11EdgeS002G038082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P05AtanP4 = N3.frac (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9316d02a470a6968
  have hBridge2 : q11EdgeS002G038082P05AtanP3 = N3.frac (46836214317418146995084442210582474569624968090990071027087090009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_823e2571fb901a32
  have hBridge3 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge10 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46836214317418146995084442210582474569624968090990071027087090009 : Int) * (3604629186754667890569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05AtanP3 * (q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P05AtanP3 * (q11EdgeS002G038082P05AtanDown ^ 2)) = q11EdgeS002G038082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05AtanDown ^ 2) 3 q11EdgeS002G038082P05AtanP3 q11EdgeS002G038082P05AtanP4 q11EdgeS002G038082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f2021bde643c4e0 : q11EdgeS002G038082P05AtanP5 = N3.frac (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanP5_exact : (q11EdgeS002G038082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P05AtanP5 = N3.frac (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f2021bde643c4e0
  have hBridge2 : q11EdgeS002G038082P05AtanP4 = N3.frac (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9316d02a470a6968
  have hBridge3 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge10 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168827185125662307885683128113897087908863208427360474451112532966985700151744665225121 : Int) * (3604629186754667890569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05AtanP4 * (q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P05AtanP4 * (q11EdgeS002G038082P05AtanDown ^ 2)) = q11EdgeS002G038082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05AtanDown ^ 2) 4 q11EdgeS002G038082P05AtanP4 q11EdgeS002G038082P05AtanP5 q11EdgeS002G038082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f756936c8985056a : q11EdgeS002G038082P05AtanP6 = N3.frac (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanP6_exact : (q11EdgeS002G038082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P05AtanP6 = N3.frac (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f756936c8985056a
  have hBridge2 : q11EdgeS002G038082P05AtanP5 = N3.frac (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f2021bde643c4e0
  have hBridge3 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60038564163 : Int) * (-60038564163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3604629186754667890569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P05AtanDown ^ 2) = (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanDown) := pow_two q11EdgeS002G038082P05AtanDown
  have hBridge10 : (q11EdgeS002G038082P05AtanDown ^ 2) = N3.frac (3604629186754667890569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (608559399021595888254336982228251275965964124084998479971937079621771942581057018342175106692047154577783849 : Int) * (3604629186754667890569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P05AtanP5 * (q11EdgeS002G038082P05AtanDown ^ 2)) = N3.frac (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P05AtanP5 * (q11EdgeS002G038082P05AtanDown ^ 2)) = q11EdgeS002G038082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P05AtanDown ^ 2) 5 q11EdgeS002G038082P05AtanP5 q11EdgeS002G038082P05AtanP6 q11EdgeS002G038082P05AtanP5_exact hBridge19
def q11EdgeS002G038082P05AtanSeries : QI := ⟨((-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243 : Rat) / (5005 * 2 ^ 507)), ((-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G038082P05AtanShifted : QI := ⟨((27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533 : Rat) / (477313995361328125 * 2 ^ 507)), ((27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G038082P05AtanPositive : QI := ⟨((286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909 : Rat) / (477313995361328125 * 2 ^ 507)), ((286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G038082P05AtanValue : QI := ⟨((788677538893 : Rat) / 549755813888), ((394338769447 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_cc746191ab75aacc : q11EdgeS002G038082P05AtanSeries.lo = N3.frac (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50a1d7cfa84a28e7 : q11EdgeS002G038082P05AtanSeries.hi = N3.frac (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanSeries_exact : atser q11EdgeS002G038082P05AtanRatio = q11EdgeS002G038082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P05AtanRatio q11EdgeS002G038082P05AtanDown q11EdgeS002G038082P05AtanUp q11EdgeS002G038082P05AtanH0 q11EdgeS002G038082P05AtanP6 q11EdgeS002G038082P05AtanSeries
    q11EdgeS002G038082P05AtanDown_exact q11EdgeS002G038082P05AtanUp_exact q11EdgeS002G038082P05AtanH0_exact q11EdgeS002G038082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P05AtanDown = N3.frac (-60038564163) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G038082P05AtanUp = N3.frac (-120077128325) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P05AtanH0 = N3.frac (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8a6068e34f757c10
  have hBridge7 : q11EdgeS002G038082P05AtanP6 = N3.frac (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f756936c8985056a
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-60038564163 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60038564162 rfl
  have hBridge11 : q11EdgeS002G038082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-60038564163 : Int) * (967033074078956319745598894365190773324640250280613196132870403241435531317954787251341562896695434724632966932002719333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-58059277265832551131120483056206365397987002495364974131007843178374610327261024448322684831801948998384054621772102522764801063279 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanH0) = N3.frac (-58059277265832551131120483056206365397987002495364974131007843178374610327261024448322684831801948998384054621772102522764801063279) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G038082P05AtanDown) = N3.frac (60038564163) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-60038564163) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (60038564163 : Int) * (2193630971587124621044743808683982197232534256016627899036038428298238135458551127319977413635419116693842910938311723155667620081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (131702453837577611505271911251570261738895228960949782911171079026717445195581707284616446180260901727020072035412522925576643245334625757203 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G038082P05AtanDown) * q11EdgeS002G038082P05AtanP6) = N3.frac (131702453837577611505271911251570261738895228960949782911171079026717445195581707284616446180260901727020072035412522925576643245334625757203) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (131702453837577611505271911251570261738895228960949782911171079026717445195581707284616446180260901727020072035412522925576643245334625757203 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (131702453837577611505271911251570261738895228960949782911171079026717445195581707284616446180260901727020072035412522925576643245334625757203 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G038082P05AtanDown) * q11EdgeS002G038082P05AtanP6) / (13 : Rat)) = N3.frac (131702453837577611505271911251570261738895228960949782911171079026717445195581707284616446180260901727020072035412522925576643245334625757203) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-58059277265832551131120483056206365397987002495364974131007843178374610327261024448322684831801948998384054621772102522764801063279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (131702453837577611505271911251570261738895228960949782911171079026717445195581707284616446180260901727020072035412522925576643245334625757203 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanH0) - (((-q11EdgeS002G038082P05AtanDown) * q11EdgeS002G038082P05AtanP6) / (13 : Rat))) = N3.frac (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-58059277265832551131120483056206365397987002495364974131007843178374610327261024448322684831801948998384054621772102522764801063279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (131702453837577611505271911251570261738895228960949782911171079026717445195581707284616446180260901727020072035412522925576643245334625757203 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-228115417903145570159973502706527382534319483351810183184078754837288104829916540044625748461505170753357850177687312540952892631295761639947507555009837933 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanH0) + (((-q11EdgeS002G038082P05AtanDown) * q11EdgeS002G038082P05AtanP6) / (13 : Rat))) = N3.frac (-228115417903145570159973502706527382534319483351810183184078754837288104829916540044625748461505170753357850177687312540952892631295761639947507555009837933) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-120077128325 : Int) * 549755813888 - (-60038564163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G038082P05AtanUp - q11EdgeS002G038082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-228115417903145570159973502706527382534319483351810183184078754837288104829916540044625748461505170753357850177687312540952892631295761639947507555009837933 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanH0) + (((-q11EdgeS002G038082P05AtanDown) * q11EdgeS002G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P05AtanUp - q11EdgeS002G038082P05AtanDown)) = N3.frac (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G038082P05AtanSeries.lo = N3.frac (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc746191ab75aacc
  have hBridge53 : q11EdgeS002G038082P05AtanSeries.hi = N3.frac (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50a1d7cfa84a28e7
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanH0) - (((-q11EdgeS002G038082P05AtanDown) * q11EdgeS002G038082P05AtanP6) / (13 : Rat))) = q11EdgeS002G038082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G038082P05AtanDown * q11EdgeS002G038082P05AtanH0) + (((-q11EdgeS002G038082P05AtanDown) * q11EdgeS002G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P05AtanUp - q11EdgeS002G038082P05AtanDown)) = q11EdgeS002G038082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_80d2d10354d8e0e0 : q11EdgeS002G038082P05AtanShifted.lo = N3.frac (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_558fa4b3d91b076e : q11EdgeS002G038082P05AtanShifted.hi = N3.frac (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanShifted_exact : atanS q11EdgeS002G038082P05AtanReduced = q11EdgeS002G038082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P05AtanReduced q11EdgeS002G038082P05AtanRatio q11EdgeS002G038082P05AtanIndex q11EdgeS002G038082P05AtanSeries q11EdgeS002G038082P05AtanShifted
    q11EdgeS002G038082P05AtanIndex_exact q11EdgeS002G038082P05AtanRatio_exact q11EdgeS002G038082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G038082P05AtanSeries.lo = N3.frac (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc746191ab75aacc
  have hBridge9 : q11EdgeS002G038082P05AtanSeries.hi = N3.frac (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50a1d7cfa84a28e7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-228115417903246981049428437467386441905983192453349132510378686170129706560767112477426346376114325416916651072017117996420160273948455655246415216842884243 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G038082P05AtanSeries.lo) = N3.frac (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-228115417901238300690450609503638601511966602814667637565910031618287850852508704894138330623528836275106778728022403631008722691404194608908098635581373293 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G038082P05AtanSeries.hi) = N3.frac (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G038082P05AtanShifted.lo = N3.frac (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80d2d10354d8e0e0
  have hBridge21 : q11EdgeS002G038082P05AtanShifted.hi = N3.frac (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_558fa4b3d91b076e
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G038082P05AtanSeries.lo) = q11EdgeS002G038082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G038082P05AtanSeries.hi) = q11EdgeS002G038082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G038082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e2ae1d83f272f72e : q11EdgeS002G038082P05AtanPositive.lo = N3.frac (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb3a55b78cd907c2 : q11EdgeS002G038082P05AtanPositive.hi = N3.frac (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P05AtanPositive_exact : atanP q11EdgeS002G038082P05AtanMagnitude = q11EdgeS002G038082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P05AtanMagnitude q11EdgeS002G038082P05AtanReduced q11EdgeS002G038082P05AtanShifted q11EdgeS002G038082P05AtanPositive
    q11EdgeS002G038082P05AtanReduced_exact q11EdgeS002G038082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P05AtanMagnitude = N3.frac (951802673684494990717) (130443349262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt7 : (1 : Int) * 130443349262500000000 < (951802673684494990717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821359324421994990716 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P05AtanShifted.lo = N3.frac (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80d2d10354d8e0e0
  have hBridge24 : q11EdgeS002G038082P05AtanShifted.hi = N3.frac (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_558fa4b3d91b076e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (27238917565842260382452860208140048987200030929486959073117962966725353193190263274594292266817605476896946377848169278018699953277329846317410516708884560934983425163811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P05AtanShifted.hi) = N3.frac (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (27238917565650697695230192716052397825126219461988870123321210640466129850130002583199273683210611748689290600118176521758235697640807437438988116450951613164734175149533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P05AtanShifted.lo) = N3.frac (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P05AtanPositive.lo = N3.frac (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2ae1d83f272f72e
  have hBridge46 : q11EdgeS002G038082P05AtanPositive.hi = N3.frac (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb3a55b78cd907c2
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P05AtanShifted.hi) = q11EdgeS002G038082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P05AtanShifted.lo) = q11EdgeS002G038082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P05AtanValue_exact : atanI q11EdgeS002G038082P05AtanArgument = q11EdgeS002G038082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P05AtanArgument q11EdgeS002G038082P05AtanMagnitude q11EdgeS002G038082P05AtanPositive q11EdgeS002G038082P05AtanValue
    q11EdgeS002G038082P05AtanMagnitude_exact q11EdgeS002G038082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P05AtanArgument = N3.frac (951802673684494990717) (130443349262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt7 : (0 : Int) * 130443349262500000000 ≤ (951802673684494990717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951802673684494990717 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P05AtanPositive.lo = N3.frac (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2ae1d83f272f72e
  have hBridge10 : q11EdgeS002G038082P05AtanPositive.hi = N3.frac (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb3a55b78cd907c2
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1577355077786 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107948908776549547669824932491047247818727662032290167485678489915751671029905419067191327460523847940765534454706036153306799241302389586710463549091972440225656428560384 rfl
  have hInt13 : (286907308813016476189446128342551661854399263964337999665594362427597253607274982664650037535969495102078162481714725340175598216478151048418697501664256500038933129362909 : Int) * 1099511627776 < ((1577355077786 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92042790350894178641405712438422158392750529379398544322962541545688144045844045620195962726135701699617618060655757735867179872615535123151710286172027559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P05AtanPositive.lo) = N3.frac (1577355077786) 1099511627776 := root129_rdn_cert (1577355077786 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1577355077788 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 118582612797911705395205669193313516077484507658739707951582539684652829631956629712268254141235981465716529117139887844969331132424770265383765046778571359772639003410431 rfl
  have hInt17 : (286907308813208038877668754330276531648029228656483435646448505710914920509378448513352255194955236153722754710378015844637978234691482426742989797491779071358493248553507 : Int) * 1099511627776 ≤ (1577355077788 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81409086329532020916024975736155890133993683752949003857058491776786985443792834975119036045423568174666623398221906044204647981493154444478408788485428640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G038082P05AtanPositive.hi) = N3.frac (1577355077788) 1099511627776 := root129_rup_cert (1577355077788 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P05AtanValue.lo = N3.frac (788677538893) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G038082P05AtanValue.hi = N3.frac (394338769447) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577355077786 : Int) * 549755813888 = (788677538893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P05AtanPositive.lo) = q11EdgeS002G038082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577355077788 : Int) * 274877906944 = (394338769447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P05AtanPositive.hi) = q11EdgeS002G038082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P05 : EV := ⟨⟨((-158487838581 : Rat) / 274877906944), ((-633951354321 : Rat) / 1099511627776)⟩, ⟨((927191916381 : Rat) / 2199023255552), ((927191916383 : Rat) / 2199023255552)⟩, ⟨((788677538893 : Rat) / 549755813888), ((394338769447 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G038082P05AtU_exact : edge q11EdgeS002G038082P05U q11EdgeS002G038082Y = q11EdgeS002G038082P05 := by
  refine q11Edge082_exact q11EdgeS002G038082P05U q11EdgeS002G038082Y q11EdgeS002G038082P05LogArgument q11EdgeS002G038082P05AtanArgument q11EdgeS002G038082P05LogValue q11EdgeS002G038082P05AtanValue q11EdgeS002G038082P05
    q11EdgeS002G038082P05LogArgument_exact q11EdgeS002G038082P05AtanArgument_exact q11EdgeS002G038082P05LogValue_exact q11EdgeS002G038082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P05U = N3.frac (951802673684494990717) (630191500502833602500) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (630191500502833602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630191500502833602499 rfl
  have hInt18 : (0 : Int) * 630191500502833602500 ≤ (951802673684494990717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951802673684494990717 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P05LogValue.lo = N3.frac (927191916381) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082P05LogValue.hi = N3.frac (927191916383) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (927191916381 : Int) * (2199023255552 : Int) = (927191916381 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.lo) = N3.frac (927191916381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (927191916383 : Int) * (2199023255552 : Int) = (927191916383 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.hi) = N3.frac (927191916383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P05AtanValue.lo = N3.frac (788677538893) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G038082P05AtanValue.hi = N3.frac (394338769447) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((927191916381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271831339171 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1271831339171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (951802673684494990717 : Int) * (-1271831339171 : Int) * (1385805765056940993570490286080000 : Int) = (-1210532469098689584782443323475607 : Int) * 630191500502833602500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1210532469098689584782443323475607) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (788677538893 : Int) * (2165321507901470302453891072 : Int) = (642985872883178291352578125 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.lo) = N3.frac (642985872883178291352578125) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1210532469098689584782443323475607 : Int) * 2165321507901470302453891072 + (642985872883178291352578125 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (-799021510453455478316793323475607 : Int) * 1385805765056940993570490286080000 * 2165321507901470302453891072 := rfl
  have hBridge57 : ((q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.lo)) = N3.frac (-799021510453455478316793323475607) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((927191916383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271831339169 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1271831339169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (951802673684494990717 : Int) * (-1271831339169 : Int) * (1385805765056940993570490286080000 : Int) = (-1210532469096785979435074333494173 : Int) * 630191500502833602500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1210532469096785979435074333494173) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (394338769447 : Int) * (1082660753950735151226945536 : Int) = (321492936441996781142734375 : Int) * 252076600201133441 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.hi) = N3.frac (321492936441996781142734375) (1082660753950735151226945536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1210532469096785979435074333494173 : Int) * 1082660753950735151226945536 + (321492936441996781142734375 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (-799021510451030099572374333494173 : Int) * 1385805765056940993570490286080000 * 1082660753950735151226945536 := rfl
  have hBridge77 : ((q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.hi)) = N3.frac (-799021510451030099572374333494173) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-633951354324 : Int) * 1385805765056940993570490286080000 ≤ (-799021510453455478316793323475607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1137665002524393529868638610259968 rfl
  have hInt80 : (-799021510453455478316793323475607 : Int) * 1099511627776 < ((-633951354324 : Int)+1) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248140762532547463701851675820031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.lo))) = N3.frac (-633951354324) 1099511627776 := root129_rdn_cert (-633951354324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-633951354321 : Int)-1) * 1385805765056940993570490286080000 < (-799021510451030099572374333494173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032785603659946292579991396810751 rfl
  have hInt84 : (-799021510451030099572374333494173 : Int) * 1099511627776 ≤ (-633951354321 : Int) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353020161396994700990498889269248 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.hi))) = N3.frac (-633951354321) 1099511627776 := root129_rup_cert (-633951354321 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P05.g.lo = N3.frac (-158487838581) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-633951354324 : Int) * 274877906944 = (-158487838581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.lo))) = q11EdgeS002G038082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P05.g.hi = N3.frac (-633951354321) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-633951354321 : Int) * 1099511627776 = (-633951354321 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P05AtanValue.hi))) = q11EdgeS002G038082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P05.l.lo = N3.frac (927191916381) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927191916381 : Int) * 2199023255552 = (927191916381 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.lo) = q11EdgeS002G038082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P05.l.hi = N3.frac (927191916383) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (927191916383 : Int) * 2199023255552 = (927191916383 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P05LogValue.hi) = q11EdgeS002G038082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P05.a.lo = N3.frac (788677538893) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (788677538893 : Int) * 549755813888 = (788677538893 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G038082P05AtanValue.lo = q11EdgeS002G038082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P05.a.hi = N3.frac (394338769447) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (394338769447 : Int) * 274877906944 = (394338769447 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G038082P05AtanValue.hi = q11EdgeS002G038082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P05_exact : edge (q11EdgeS002G038082X - pinnedEdge 5) q11EdgeS002G038082Y = q11EdgeS002G038082P05 := by
  rw [q11EdgeS002G038082P05U_exact]
  exact q11EdgeS002G038082P05AtU_exact

end Li2Lean.P0.Q11Data
end
