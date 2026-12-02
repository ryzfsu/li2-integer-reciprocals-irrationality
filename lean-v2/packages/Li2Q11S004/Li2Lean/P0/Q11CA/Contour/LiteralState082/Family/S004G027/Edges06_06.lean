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
def q11EdgeS004G027082P06U : Rat := ((5785932659363766167601 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082P06LogArgument : Rat := ((61882953710655721215378612986809118822095201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082P06AtanArgument : Rat := ((5785932659363766167601 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082P06U_exact : q11EdgeS004G027082X - pinnedEdge 6 = q11EdgeS004G027082P06U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (32 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (5785932659363766167601 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 6) = N3.frac (5785932659363766167601) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P06U = N3.frac (5785932659363766167601) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5785932659363766167601 : Int) * 6083348409525503245000 = (5785932659363766167601 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 6) = q11EdgeS004G027082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P06LogArgument_exact : q11EdgeS004G027082P06U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P06LogArgument := by
  have hBridge1 : q11EdgeS004G027082P06U = N3.frac (5785932659363766167601) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5785932659363766167601 : Int) * (5785932659363766167601 : Int) * (37007127871676469940066328070505530025000000 : Int) = (33477016738692263379856112986809118822095201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082P06U * q11EdgeS004G027082P06U) = N3.frac (33477016738692263379856112986809118822095201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06U ^ 2) = (q11EdgeS004G027082P06U * q11EdgeS004G027082P06U) := pow_two q11EdgeS004G027082P06U
  have hBridge8 : (q11EdgeS004G027082P06U ^ 2) = N3.frac (33477016738692263379856112986809118822095201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33477016738692263379856112986809118822095201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (61882953710655721215378612986809118822095201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P06U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (61882953710655721215378612986809118822095201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P06LogArgument = N3.frac (61882953710655721215378612986809118822095201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61882953710655721215378612986809118822095201 : Int) * 37007127871676469940066328070505530025000000 = (61882953710655721215378612986809118822095201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082P06U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P06AtanArgument_exact : q11EdgeS004G027082P06U / q11EdgeS004G027082Y = q11EdgeS004G027082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P06U = N3.frac (5785932659363766167601) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5785932659363766167601 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (5785932659363766167601 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P06U / q11EdgeS004G027082Y) = N3.frac (5785932659363766167601) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P06AtanArgument = N3.frac (5785932659363766167601) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5785932659363766167601 : Int) * 5329722035150000000000 = (5785932659363766167601 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P06U / q11EdgeS004G027082Y) = q11EdgeS004G027082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P06LogK : Int := 1
def q11EdgeS004G027082P06LogDown : Rat := ((459648121045 : Rat) / 549755813888)
def q11EdgeS004G027082P06LogUp : Rat := ((919296242091 : Rat) / 1099511627776)
def q11EdgeS004G027082P06LogY : Rat := ((-90107692843 : Rat) / 1009403934933)
theorem q11EdgeS004G027082P06LogK_exact : logRed q11EdgeS004G027082P06LogArgument = q11EdgeS004G027082P06LogK := by
  have hBridge1 : q11EdgeS004G027082P06LogArgument = N3.frac (61882953710655721215378612986809118822095201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7871074537437206135381920635547450507944801 : Int) * 61882953710655721215378612986809118822095201 + (-13161933099545937139893979289320445943036851 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P06LogArgument.num = (61882953710655721215378612986809118822095201 : Int) ∧ q11EdgeS004G027082P06LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (7871074537437206135381920635547450507944801) (-13161933099545937139893979289320445943036851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 61882953710655721215378612986809118822095201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (61882953710655721215378612986809118822095201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 61882953710655721215378612986809118822095201 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (61882953710655721215378612986809118822095201 : Int) * 1 * (74014255743352939880132656141011060050000000 : Int) = (61882953710655721215378612986809118822095201 : Int) * 37007127871676469940066328070505530025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P06LogArgument / pow2z (1 : Int)) = N3.frac (61882953710655721215378612986809118822095201) (74014255743352939880132656141011060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (61882953710655721215378612986809118822095201 : Int) * 3 ≤ (4 : Int) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110408161841444595874394785603616883733714397 rfl
  have hBridge42 : (q11EdgeS004G027082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (74014255743352939880132656141011060050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74014255743352939880132656141011060049999999 rfl
  have hInt45 : (2 : Int) * 74014255743352939880132656141011060050000000 ≤ (61882953710655721215378612986809118822095201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37620349645261283885870526678405236366285603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 61882953710655721215378612986809118822095201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G027082P06LogDown_exact : rdn (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK) = q11EdgeS004G027082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogArgument = N3.frac (61882953710655721215378612986809118822095201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74014255743352939880132656141011060050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61882953710655721215378612986809118822095201 : Int) * 1 * (74014255743352939880132656141011060050000000 : Int) = (61882953710655721215378612986809118822095201 : Int) * 37007127871676469940066328070505530025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK) = N3.frac (61882953710655721215378612986809118822095201) (74014255743352939880132656141011060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (74014255743352939880132656141011060050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (919296242090 : Int) * 74014255743352939880132656141011060050000000 ≤ (61882953710655721215378612986809118822095201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37374221488550008141998815189766701847902976 rfl
  have hInt18 : (61882953710655721215378612986809118822095201 : Int) * 1099511627776 < ((919296242090 : Int)+1) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36640034254802931738133840951244358202097023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK)) = N3.frac (919296242090) 1099511627776 := root129_rdn_cert (919296242090 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P06LogDown = N3.frac (459648121045) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (919296242090 : Int) * 549755813888 = (459648121045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK)) = q11EdgeS004G027082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P06LogUp_exact : rup (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK) = q11EdgeS004G027082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogArgument = N3.frac (61882953710655721215378612986809118822095201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74014255743352939880132656141011060050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61882953710655721215378612986809118822095201 : Int) * 1 * (74014255743352939880132656141011060050000000 : Int) = (61882953710655721215378612986809118822095201 : Int) * 37007127871676469940066328070505530025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK) = N3.frac (61882953710655721215378612986809118822095201) (74014255743352939880132656141011060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (74014255743352939880132656141011060050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((919296242091 : Int)-1) * 74014255743352939880132656141011060050000000 < (61882953710655721215378612986809118822095201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37374221488550008141998815189766701847902975 rfl
  have hInt18 : (61882953710655721215378612986809118822095201 : Int) * 1099511627776 ≤ (919296242091 : Int) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36640034254802931738133840951244358202097024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK)) = N3.frac (919296242091) 1099511627776 := root129_rup_cert (919296242091 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P06LogUp = N3.frac (919296242091) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (919296242091 : Int) * 1099511627776 = (919296242091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P06LogArgument / pow2z q11EdgeS004G027082P06LogK)) = q11EdgeS004G027082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P06LogY_exact : logCoordinate q11EdgeS004G027082P06LogDown = q11EdgeS004G027082P06LogY := by
  have hBridge1 : q11EdgeS004G027082P06LogDown = N3.frac (459648121045) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((459648121045 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-90107692843 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P06LogDown - (1 : Rat)) = N3.frac (-90107692843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((459648121045 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1009403934933 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P06LogDown + (1 : Rat)) = N3.frac (1009403934933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-90107692843 : Int) * 549755813888 * (1009403934933 : Int) = (-90107692843 : Int) * 549755813888 * (1009403934933 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P06LogDown - (1 : Rat)) / (q11EdgeS004G027082P06LogDown + (1 : Rat))) = N3.frac (-90107692843) (1009403934933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P06LogDown = ((q11EdgeS004G027082P06LogDown - (1 : Rat)) / (q11EdgeS004G027082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P06LogDown = N3.frac (-90107692843) (1009403934933) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt23 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-90107692843 : Int) * 1009403934933 = (-90107692843 : Int) * 1009403934933 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P06LogDown = q11EdgeS004G027082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P06LogH0 : Rat := ((20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668 : Rat) / 20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565)
def q11EdgeS004G027082P06LogH1 : Rat := ((6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447 : Rat) / 19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085)
def q11EdgeS004G027082P06LogH2 : Rat := ((3900692584832645242356619782420290332368630891226574603813736087469012448 : Rat) / 19392392612671053087062306506008061115971028171143997636468729246380389765)
def q11EdgeS004G027082P06LogH3 : Rat := ((3830295508727043043605821288807324726644596387757 : Rat) / 26645841735742730278987331819265357588629586965439)
def q11EdgeS004G027082P06LogH4 : Rat := ((417812367008365221320860 : Rat) / 3735953114146821691619793)
def q11EdgeS004G027082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P06LogP1 : Rat := ((8119396309488433422649 : Rat) / 1018896303858224097714489)
def q11EdgeS004G027082P06LogP2 : Rat := ((65924596430534392539335622413442616666177201 : Rat) / 1038149678015950530350155785166182763193360531121)
def q11EdgeS004G027082P06LogP3 : Rat := ((535267924962595297952758751656019442162587545944570529159160825449 : Rat) / 1057766869782057441112489445782257879052965172971490780171021595257112169)
def q11EdgeS004G027082P06LogP4 : Rat := ((4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401 : Rat) / 1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641)
def q11EdgeS004G027082P06LogP5 : Rat := ((35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249 : Rat) / 1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449)
def q11EdgeS004G027082P06LogP6 : Rat := ((286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601 : Rat) / 1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561)
theorem q11EdgeS004G027082P06LogH6_exact : hsum (q11EdgeS004G027082P06LogY ^ 2) 6 0 = q11EdgeS004G027082P06LogH6 := by
  have hBridge1 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt2 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge6 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge8 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P06LogH5_exact : hsum (q11EdgeS004G027082P06LogY ^ 2) 5 1 = q11EdgeS004G027082P06LogH5 := by
  have hBridge1 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt2 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge6 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge8 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8119396309488433422649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1018896303858224097714489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH6)) = q11EdgeS004G027082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 5 0 q11EdgeS004G027082P06LogH6 q11EdgeS004G027082P06LogH5 q11EdgeS004G027082P06LogH6_exact hBridge32
theorem q11EdgeS004G027082P06LogH4_exact : hsum (q11EdgeS004G027082P06LogY ^ 2) 4 2 = q11EdgeS004G027082P06LogH4 := by
  have hBridge1 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt2 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge6 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge8 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogH4 = N3.frac (417812367008365221320860) (3735953114146821691619793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11207859342440465074859379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8119396309488433422649 : Int) * (1 : Int) * (11207859342440465074859379 : Int) = (8119396309488433422649 : Int) * 1018896303858224097714489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH5) = N3.frac (8119396309488433422649) (11207859342440465074859379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11207859342440465074859379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3735953114146821691619793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11207859342440465074859379 + (8119396309488433422649 : Int) * 9) * (3735953114146821691619793 : Int) = (417812367008365221320860 : Int) * 9 * 11207859342440465074859379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH5)) = N3.frac (417812367008365221320860) (3735953114146821691619793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3735953114146821691619793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3735953114146821691619793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (417812367008365221320860 : Int) * 3735953114146821691619793 = (417812367008365221320860 : Int) * 3735953114146821691619793 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH5)) = q11EdgeS004G027082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 4 1 q11EdgeS004G027082P06LogH5 q11EdgeS004G027082P06LogH4 q11EdgeS004G027082P06LogH5_exact hBridge32
theorem q11EdgeS004G027082P06LogH3_exact : hsum (q11EdgeS004G027082P06LogY ^ 2) 3 3 = q11EdgeS004G027082P06LogH3 := by
  have hBridge1 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt2 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge6 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge8 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogH3 = N3.frac (3830295508727043043605821288807324726644596387757) (26645841735742730278987331819265357588629586965439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P06LogH4 = N3.frac (417812367008365221320860) (3735953114146821691619793) := rfl
  have hInt19 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3735953114146821691619793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3806548819391818611283904545609336798375655280777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8119396309488433422649 : Int) * (417812367008365221320860 : Int) * (3806548819391818611283904545609336798375655280777 : Int) = (3392384190746347474559534742569704038420158140 : Int) * 1018896303858224097714489 * 3735953114146821691619793 := rfl
  have hBridge23 : ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH4) = N3.frac (3392384190746347474559534742569704038420158140) (3806548819391818611283904545609336798375655280777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3806548819391818611283904545609336798375655280777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26645841735742730278987331819265357588629586965439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3806548819391818611283904545609336798375655280777 + (3392384190746347474559534742569704038420158140 : Int) * 7) * (26645841735742730278987331819265357588629586965439 : Int) = (3830295508727043043605821288807324726644596387757 : Int) * 7 * 3806548819391818611283904545609336798375655280777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH4)) = N3.frac (3830295508727043043605821288807324726644596387757) (26645841735742730278987331819265357588629586965439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26645841735742730278987331819265357588629586965439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26645841735742730278987331819265357588629586965439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3830295508727043043605821288807324726644596387757 : Int) * 26645841735742730278987331819265357588629586965439 = (3830295508727043043605821288807324726644596387757 : Int) * 26645841735742730278987331819265357588629586965439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH4)) = q11EdgeS004G027082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 3 2 q11EdgeS004G027082P06LogH4 q11EdgeS004G027082P06LogH3 q11EdgeS004G027082P06LogH4_exact hBridge32
theorem q11EdgeS004G027082P06LogH2_exact : hsum (q11EdgeS004G027082P06LogY ^ 2) 2 4 = q11EdgeS004G027082P06LogH2 := by
  have hBridge1 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt2 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge6 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge8 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogH2 = N3.frac (3900692584832645242356619782420290332368630891226574603813736087469012448) (19392392612671053087062306506008061115971028171143997636468729246380389765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P06LogH3 = N3.frac (3830295508727043043605821288807324726644596387757) (26645841735742730278987331819265357588629586965439) := rfl
  have hInt19 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26645841735742730278987331819265357588629586965439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3878478522534210617412461301201612223194205634228799527293745849276077953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8119396309488433422649 : Int) * (3830295508727043043605821288807324726644596387757 : Int) * (3878478522534210617412461301201612223194205634228799527293745849276077953 : Int) = (4442812459686924988831696243735621834885051399555015303998047638586899 : Int) * 1018896303858224097714489 * 26645841735742730278987331819265357588629586965439 := rfl
  have hBridge23 : ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH3) = N3.frac (4442812459686924988831696243735621834885051399555015303998047638586899) (3878478522534210617412461301201612223194205634228799527293745849276077953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3878478522534210617412461301201612223194205634228799527293745849276077953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19392392612671053087062306506008061115971028171143997636468729246380389765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3878478522534210617412461301201612223194205634228799527293745849276077953 + (4442812459686924988831696243735621834885051399555015303998047638586899 : Int) * 5) * (19392392612671053087062306506008061115971028171143997636468729246380389765 : Int) = (3900692584832645242356619782420290332368630891226574603813736087469012448 : Int) * 5 * 3878478522534210617412461301201612223194205634228799527293745849276077953 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH3)) = N3.frac (3900692584832645242356619782420290332368630891226574603813736087469012448) (19392392612671053087062306506008061115971028171143997636468729246380389765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19392392612671053087062306506008061115971028171143997636468729246380389765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19392392612671053087062306506008061115971028171143997636468729246380389765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3900692584832645242356619782420290332368630891226574603813736087469012448 : Int) * 19392392612671053087062306506008061115971028171143997636468729246380389765 = (3900692584832645242356619782420290332368630891226574603813736087469012448 : Int) * 19392392612671053087062306506008061115971028171143997636468729246380389765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH3)) = q11EdgeS004G027082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 2 3 q11EdgeS004G027082P06LogH3 q11EdgeS004G027082P06LogH2 q11EdgeS004G027082P06LogH3_exact hBridge32
theorem q11EdgeS004G027082P06LogH1_exact : hsum (q11EdgeS004G027082P06LogY ^ 2) 1 5 = q11EdgeS004G027082P06LogH1 := by
  have hBridge1 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt2 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge6 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge8 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogH1 = N3.frac (6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447) (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P06LogH2 = N3.frac (3900692584832645242356619782420290332368630891226574603813736087469012448) (19392392612671053087062306506008061115971028171143997636468729246380389765) := rfl
  have hInt19 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19392392612671053087062306506008061115971028171143997636468729246380389765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8119396309488433422649 : Int) * (3900692584832645242356619782420290332368630891226574603813736087469012448 : Int) * (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) = (31671268977739077793408132823692338318312128973671526498282333171581085107848750221704626134752 : Int) * 1018896303858224097714489 * 19392392612671053087062306506008061115971028171143997636468729246380389765 := rfl
  have hBridge23 : ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH2) = N3.frac (31671268977739077793408132823692338318312128973671526498282333171581085107848750221704626134752) (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 + (31671268977739077793408132823692338318312128973671526498282333171581085107848750221704626134752 : Int) * 3) * (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) = (6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447 : Int) * 3 * 19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH2)) = N3.frac (6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447) (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447 : Int) * 19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 = (6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447 : Int) * 19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH2)) = q11EdgeS004G027082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 1 4 q11EdgeS004G027082P06LogH2 q11EdgeS004G027082P06LogH1 q11EdgeS004G027082P06LogH2_exact hBridge32
theorem q11EdgeS004G027082P06LogH0_exact : hsum (q11EdgeS004G027082P06LogY ^ 2) 0 6 = q11EdgeS004G027082P06LogH0 := by
  have hBridge1 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt2 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge6 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge8 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P06LogH0 = N3.frac (20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668) (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P06LogH1 = N3.frac (6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447) (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085) := rfl
  have hInt19 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8119396309488433422649 : Int) * (6617950320983760943813160709071125402397974961584908853654738659753570557358763820252453128736447 : Int) * (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) = (53733761412573341982334079969390991077008555174038456038979227559380034689110875285189762967799745910481314424881588103 : Int) * 1018896303858224097714489 * 19758837156018065598059257728742299192238988497833711981469368979745968416752745210092245507805085 := rfl
  have hBridge23 : ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH1) = N3.frac (53733761412573341982334079969390991077008555174038456038979227559380034689110875285189762967799745910481314424881588103) (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 + (53733761412573341982334079969390991077008555174038456038979227559380034689110875285189762967799745910481314424881588103 : Int) * 1) * (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) = (20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668 : Int) * 1 * 20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH1)) = N3.frac (20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668) (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668 : Int) * 20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 = (20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668 : Int) * 20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P06LogY ^ 2) * q11EdgeS004G027082P06LogH1)) = q11EdgeS004G027082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 0 5 q11EdgeS004G027082P06LogH1 q11EdgeS004G027082P06LogH0 q11EdgeS004G027082P06LogH1_exact hBridge32
theorem q11EdgeS004G027082P06LogP0_exact : (q11EdgeS004G027082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P06LogP0 := by
  have hBridge1 : q11EdgeS004G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P06LogP1_exact : (q11EdgeS004G027082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P06LogP1 := by
  have hBridge1 : q11EdgeS004G027082P06LogP1 = N3.frac (8119396309488433422649) (1018896303858224097714489) := rfl
  have hBridge2 : q11EdgeS004G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt4 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge8 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge10 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8119396309488433422649 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1 * 1018896303858224097714489 := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogP0 * (q11EdgeS004G027082P06LogY ^ 2)) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8119396309488433422649 : Int) * 1018896303858224097714489 = (8119396309488433422649 : Int) * 1018896303858224097714489 := rfl
  have hBridge19 : (q11EdgeS004G027082P06LogP0 * (q11EdgeS004G027082P06LogY ^ 2)) = q11EdgeS004G027082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 0 q11EdgeS004G027082P06LogP0 q11EdgeS004G027082P06LogP1 q11EdgeS004G027082P06LogP0_exact hBridge19
theorem q11EdgeS004G027082P06LogP2_exact : (q11EdgeS004G027082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P06LogP2 := by
  have hBridge1 : q11EdgeS004G027082P06LogP2 = N3.frac (65924596430534392539335622413442616666177201) (1038149678015950530350155785166182763193360531121) := rfl
  have hBridge2 : q11EdgeS004G027082P06LogP1 = N3.frac (8119396309488433422649) (1018896303858224097714489) := rfl
  have hBridge3 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt4 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge8 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge10 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge9.trans hBridge8
  have hInt11 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1038149678015950530350155785166182763193360531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8119396309488433422649 : Int) * (8119396309488433422649 : Int) * (1038149678015950530350155785166182763193360531121 : Int) = (65924596430534392539335622413442616666177201 : Int) * 1018896303858224097714489 * 1018896303858224097714489 := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogP1 * (q11EdgeS004G027082P06LogY ^ 2)) = N3.frac (65924596430534392539335622413442616666177201) (1038149678015950530350155785166182763193360531121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1038149678015950530350155785166182763193360531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1038149678015950530350155785166182763193360531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65924596430534392539335622413442616666177201 : Int) * 1038149678015950530350155785166182763193360531121 = (65924596430534392539335622413442616666177201 : Int) * 1038149678015950530350155785166182763193360531121 := rfl
  have hBridge19 : (q11EdgeS004G027082P06LogP1 * (q11EdgeS004G027082P06LogY ^ 2)) = q11EdgeS004G027082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 1 q11EdgeS004G027082P06LogP1 q11EdgeS004G027082P06LogP2 q11EdgeS004G027082P06LogP1_exact hBridge19
theorem q11EdgeS004G027082P06LogP3_exact : (q11EdgeS004G027082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P06LogP3 := by
  have hBridge1 : q11EdgeS004G027082P06LogP3 = N3.frac (535267924962595297952758751656019442162587545944570529159160825449) (1057766869782057441112489445782257879052965172971490780171021595257112169) := rfl
  have hBridge2 : q11EdgeS004G027082P06LogP2 = N3.frac (65924596430534392539335622413442616666177201) (1038149678015950530350155785166182763193360531121) := rfl
  have hBridge3 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt4 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge8 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge10 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge9.trans hBridge8
  have hInt11 : (1038149678015950530350155785166182763193360531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1057766869782057441112489445782257879052965172971490780171021595257112169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65924596430534392539335622413442616666177201 : Int) * (8119396309488433422649 : Int) * (1057766869782057441112489445782257879052965172971490780171021595257112169 : Int) = (535267924962595297952758751656019442162587545944570529159160825449 : Int) * 1038149678015950530350155785166182763193360531121 * 1018896303858224097714489 := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogP2 * (q11EdgeS004G027082P06LogY ^ 2)) = N3.frac (535267924962595297952758751656019442162587545944570529159160825449) (1057766869782057441112489445782257879052965172971490780171021595257112169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1057766869782057441112489445782257879052965172971490780171021595257112169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1057766869782057441112489445782257879052965172971490780171021595257112169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535267924962595297952758751656019442162587545944570529159160825449 : Int) * 1057766869782057441112489445782257879052965172971490780171021595257112169 = (535267924962595297952758751656019442162587545944570529159160825449 : Int) * 1057766869782057441112489445782257879052965172971490780171021595257112169 := rfl
  have hBridge19 : (q11EdgeS004G027082P06LogP2 * (q11EdgeS004G027082P06LogY ^ 2)) = q11EdgeS004G027082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 2 q11EdgeS004G027082P06LogP2 q11EdgeS004G027082P06LogP3 q11EdgeS004G027082P06LogP2_exact hBridge19
theorem q11EdgeS004G027082P06LogP4_exact : (q11EdgeS004G027082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P06LogP4 := by
  have hBridge1 : q11EdgeS004G027082P06LogP4 = N3.frac (4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401) (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641) := rfl
  have hBridge2 : q11EdgeS004G027082P06LogP3 = N3.frac (535267924962595297952758751656019442162587545944570529159160825449) (1057766869782057441112489445782257879052965172971490780171021595257112169) := rfl
  have hBridge3 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt4 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge8 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge10 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge9.trans hBridge8
  have hInt11 : (1057766869782057441112489445782257879052965172971490780171021595257112169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (535267924962595297952758751656019442162587545944570529159160825449 : Int) * (8119396309488433422649 : Int) * (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 : Int) = (4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401 : Int) * 1057766869782057441112489445782257879052965172971490780171021595257112169 * 1018896303858224097714489 := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogP3 * (q11EdgeS004G027082P06LogY ^ 2)) = N3.frac (4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401) (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401 : Int) * 1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 = (4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401 : Int) * 1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 := rfl
  have hBridge19 : (q11EdgeS004G027082P06LogP3 * (q11EdgeS004G027082P06LogY ^ 2)) = q11EdgeS004G027082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 3 q11EdgeS004G027082P06LogP3 q11EdgeS004G027082P06LogP4 q11EdgeS004G027082P06LogP3_exact hBridge19
theorem q11EdgeS004G027082P06LogP5_exact : (q11EdgeS004G027082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P06LogP5 := by
  have hBridge1 : q11EdgeS004G027082P06LogP5 = N3.frac (35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249) (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449) := rfl
  have hBridge2 : q11EdgeS004G027082P06LogP4 = N3.frac (4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401) (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641) := rfl
  have hBridge3 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt4 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge8 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge10 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge9.trans hBridge8
  have hInt11 : (1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4346052414528827969882093191244231796110290471290474206448875402883589845787695132194401 : Int) * (8119396309488433422649 : Int) * (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 : Int) = (35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249 : Int) * 1077754753964621759894141330658670865031217554427293380807420126167961913641058829641395209516641 * 1018896303858224097714489 := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogP4 * (q11EdgeS004G027082P06LogY ^ 2)) = N3.frac (35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249) (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249 : Int) * 1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 = (35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249 : Int) * 1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 := rfl
  have hBridge19 : (q11EdgeS004G027082P06LogP4 * (q11EdgeS004G027082P06LogY ^ 2)) = q11EdgeS004G027082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 4 q11EdgeS004G027082P06LogP4 q11EdgeS004G027082P06LogP5 q11EdgeS004G027082P06LogP4_exact hBridge19
theorem q11EdgeS004G027082P06LogP6_exact : (q11EdgeS004G027082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P06LogP6 := by
  have hBridge1 : q11EdgeS004G027082P06LogP6 = N3.frac (286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601) (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561) := rfl
  have hBridge2 : q11EdgeS004G027082P06LogP5 = N3.frac (35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249) (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449) := rfl
  have hBridge3 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hInt4 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge8 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge10 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge9.trans hBridge8
  have hInt11 : (1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35287321935368661048596896602190479829254132064566608638682680531899983791625871646450472578692576790464388249 : Int) * (8119396309488433422649 : Int) * (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 : Int) = (286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601 : Int) * 1098120335280182805228282869404749194974040909357279158145253334663057639893518092717735030646765651517418850550512311449 * 1018896303858224097714489 := rfl
  have hBridge15 : (q11EdgeS004G027082P06LogP5 * (q11EdgeS004G027082P06LogY ^ 2)) = N3.frac (286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601) (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601 : Int) * 1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 = (286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601 : Int) * 1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 := rfl
  have hBridge19 : (q11EdgeS004G027082P06LogP5 * (q11EdgeS004G027082P06LogY ^ 2)) = q11EdgeS004G027082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06LogY ^ 2) 5 q11EdgeS004G027082P06LogP5 q11EdgeS004G027082P06LogP6 q11EdgeS004G027082P06LogP5_exact hBridge19
def q11EdgeS004G027082P06LogPositive : QI := ⟨((35331034445 : Rat) / 68719476736), ((565296551123 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P06LogPositive_exact : logPos q11EdgeS004G027082P06LogArgument q11EdgeS004G027082P06LogK = q11EdgeS004G027082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P06LogArgument q11EdgeS004G027082P06LogK q11EdgeS004G027082P06LogDown q11EdgeS004G027082P06LogUp q11EdgeS004G027082P06LogY q11EdgeS004G027082P06LogH0 q11EdgeS004G027082P06LogP6 q11EdgeS004G027082P06LogPositive
    q11EdgeS004G027082P06LogDown_exact q11EdgeS004G027082P06LogUp_exact q11EdgeS004G027082P06LogY_exact q11EdgeS004G027082P06LogH0_exact q11EdgeS004G027082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P06LogDown = N3.frac (459648121045) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G027082P06LogUp = N3.frac (919296242091) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P06LogY = N3.frac (-90107692843) (1009403934933) := rfl
  have hBridge7 : q11EdgeS004G027082P06LogH0 = N3.frac (20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668) (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565) := rfl
  have hBridge8 : q11EdgeS004G027082P06LogP6 = N3.frac (286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601) (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (459648121045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459648121044 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1009403934933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009403934932 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-90107692843 : Int) * 1 < (0 : Int) * 1009403934933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90107692842 rfl
  have hBridge16 : q11EdgeS004G027082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082P06LogY) = N3.frac (90107692843) (1009403934933) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90107692843) (1009403934933))
  have hInt18 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-90107692843 : Int) * (20185939908215924771167520019056459565601091893390823022035290363048770099403609241776998658158503357063160241184273964668 : Int) * (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 : Int) = (-1818908472996776161401557956375192965212232396995077582624528964739916533145982999043637918591769576506831597563522356970265978471124 : Int) * 1009403934933 * 20132206146803351429185185939087068574524083338216784565996311135489390064714498366491808895190703611152678926759392376565 := rfl
  have hBridge22 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0) = N3.frac (-1818908472996776161401557956375192965212232396995077582624528964739916533145982999043637918591769576506831597563522356970265978471124) (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1818908472996776161401557956375192965212232396995077582624528964739916533145982999043637918591769576506831597563522356970265978471124 : Int) * (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 : Int) = (-3637816945993552322803115912750385930424464793990155165249057929479833066291965998087275837183539153013663195127044713940531956942248 : Int) * 1 * 20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) = N3.frac (-3637816945993552322803115912750385930424464793990155165249057929479833066291965998087275837183539153013663195127044713940531956942248) (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1129392538547572356003918022832931689991563711444592965688943271555862599598222253134599227326746779605265874652334810416411303659138322671336986210139269413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90107692843 : Int) * (286511751493762550501258961784258574767112404761686864706689796247165157385720676265389168919515989211869956616209353399607046051601 : Int) * (1129392538547572356003918022832931689991563711444592965688943271555862599598222253134599227326746779605265874652334810416411303659138322671336986210139269413 : Int) = (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643 : Int) * 1009403934933 * 1118870750808532063339033516920703242181486867961092885815168230848514446364896250420350576605301492348373968484356925262891131538685777447884561 := rfl
  have hBridge32 : ((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) = N3.frac (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643) (1129392538547572356003918022832931689991563711444592965688943271555862599598222253134599227326746779605265874652334810416411303659138322671336986210139269413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1009403934933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-90107692843 : Int) * (-90107692843 : Int) * (1018896303858224097714489 : Int) = (8119396309488433422649 : Int) * 1009403934933 * 1009403934933 := rfl
  have hBridge37 : (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) = N3.frac (8119396309488433422649) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082P06LogY ^ 2) = (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogY) := pow_two q11EdgeS004G027082P06LogY
  have hBridge39 : (q11EdgeS004G027082P06LogY ^ 2) = N3.frac (8119396309488433422649) (1018896303858224097714489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1018896303858224097714489 - (8119396309488433422649 : Int) * 1) * (1018896303858224097714489 : Int) = (1010776907548735664291840 : Int) * 1 * 1018896303858224097714489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2)) = N3.frac (1010776907548735664291840) (1018896303858224097714489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1129392538547572356003918022832931689991563711444592965688943271555862599598222253134599227326746779605265874652334810416411303659138322671336986210139269413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1018896303858224097714489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1120392618168311755502580735212519364754522080420592854186065163002775149460237357822544544512337730494054718428953353921216152666107952011903512788368097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1010776907548735664291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643 : Int) * 1018896303858224097714489 * (1120392618168311755502580735212519364754522080420592854186065163002775149460237357822544544512337730494054718428953353921216152666107952011903512788368097280 : Int) = (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643 : Int) * 1129392538547572356003918022832931689991563711444592965688943271555862599598222253134599227326746779605265874652334810416411303659138322671336986210139269413 * (1010776907548735664291840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))) = N3.frac (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643) (1120392618168311755502580735212519364754522080420592854186065163002775149460237357822544544512337730494054718428953353921216152666107952011903512788368097280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1120392618168311755502580735212519364754522080420592854186065163002775149460237357822544544512337730494054718428953353921216152666107952011903512788368097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643 : Int) * (560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 : Int) = (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643 : Int) * 1 * 1120392618168311755502580735212519364754522080420592854186065163002775149460237357822544544512337730494054718428953353921216152666107952011903512788368097280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2)))) = N3.frac (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643) (560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G027082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G027082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((919296242091 : Int) * 549755813888 - (459648121045 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G027082P06LogUp - q11EdgeS004G027082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (919296242090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (459648121045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (919296242090 : Int) = (1 : Int) * 1099511627776 * (459648121045 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082P06LogUp - q11EdgeS004G027082P06LogDown) / q11EdgeS004G027082P06LogDown) = N3.frac (1) (919296242090) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3637816945993552322803115912750385930424464793990155165249057929479833066291965998087275837183539153013663195127044713940531956942248 : Int) * 560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 - (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643 : Int) * 20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145) * (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) = (-1103106408870208613207139701928596005505246275325131747130210573327067378322958476596052361584293682127355258808239195938730340118702429811747092081209604969 : Int) * 20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 * 560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) = N3.frac (-1103106408870208613207139701928596005505246275325131747130210573327067378322958476596052361584293682127355258808239195938730340118702429811747092081209604969) (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1103106408870208613207139701928596005505246275325131747130210573327067378322958476596052361584293682127355258808239195938730340118702429811747092081209604969 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040) * (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 : Int) = (302140903983046051162928380381586967203185657358121958775556821932190326493329703874722537485214113891023299422547455475369524902572994771794219915159674134222329700915943 : Int) * 6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) + ((q11EdgeS004G027082P06LogK : Rat) * L2.lo)) = N3.frac (302140903983046051162928380381586967203185657358121958775556821932190326493329703874722537485214113891023299422547455475369524902572994771794219915159674134222329700915943) (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3637816945993552322803115912750385930424464793990155165249057929479833066291965998087275837183539153013663195127044713940531956942248 : Int) * 560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 + (25816912899509902330943718213257046887603914826321170619538101447521812111204271571115927584858788944130479700433128051115429542516218836391643 : Int) * 20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145) * (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) = (-1103106408869640641123350484077315243704554620293604461004031507573437540091112996729605867609729131720488365451468325385320811301577890361811735266808988823 : Int) * 20321528103465632791971575984865749868820616879370844640303419089725555635994930168352032653518547604538446852515277975020833494045145 * 560196309084155877751290367606259682377261040210296427093032581501387574730118678911272272256168865247027359214476676960608076333053976005951756394184048640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) = N3.frac (-1103106408869640641123350484077315243704554620293604461004031507573437540091112996729605867609729131720488365451468325385320811301577890361811735266808988823) (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (919296242090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1103106408869640641123350484077315243704554620293604461004031507573437540091112996729605867609729131720488365451468325385320811301577890361811735266808988823 : Int) * 919296242090 + (1 : Int) * 6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040) * (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) = (-1103106408862937514190169315659922878375921476999875116523715857925872734829748259367274216627722673777807820584326301418125630175710607051046783572275004567 : Int) * 6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 * 919296242090 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) + ((q11EdgeS004G027082P06LogUp - q11EdgeS004G027082P06LogDown) / q11EdgeS004G027082P06LogDown)) = N3.frac (-1103106408862937514190169315659922878375921476999875116523715857925872734829748259367274216627722673777807820584326301418125630175710607051046783572275004567) (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1103106408862937514190169315659922878375921476999875116523715857925872734829748259367274216627722673777807820584326301418125630175710607051046783572275004567 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040) * (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 : Int) = (302140903983739477201969188646185703182703497969477309948256233977050012790864033825559997838932138508940496956987567783711696656871306597285838772409715536854610939503897 : Int) * 6162159399925714655264194043668856506149871442313260698023358396515263322031305468023994994817857517717300951359243446566688839663593736065469320336024535040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) + ((q11EdgeS004G027082P06LogUp - q11EdgeS004G027082P06LogDown) / q11EdgeS004G027082P06LogDown)) + ((q11EdgeS004G027082P06LogK : Rat) * L2.hi)) = N3.frac (302140903983739477201969188646185703182703497969477309948256233977050012790864033825559997838932138508940496956987567783711696656871306597285838772409715536854610939503897) (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (565296551120 : Int) * 587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 ≤ (302140903983046051162928380381586967203185657358121958775556821932190326493329703874722537485214113891023299422547455475369524902572994771794219915159674134222329700915943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416574319680523147146783490915030654632948243984793688475798704498115037473077077896667409800769711232478170862595142517213124751766937834989011564037237341039726080032768 rfl
  have hInt115 : (302140903983046051162928380381586967203185657358121958775556821932190326493329703874722537485214113891023299422547455475369524902572994771794219915159674134222329700915943 : Int) * 1099511627776 < ((565296551120 : Int)+1) * 587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171094995650527215942224272343794314291561895701148074259888398441038950605164791841338704664739466711447777410037785049953093020105938910756582492666762658960273919967231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) + ((q11EdgeS004G027082P06LogK : Rat) * L2.lo))) = N3.frac (565296551120) 1099511627776 := root129_rdn_cert (565296551120 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((565296551123 : Int)-1) * 587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 < (302140903983739477201969188646185703182703497969477309948256233977050012790864033825559997838932138508940496956987567783711696656871306597285838772409715536854610939503897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3665681946445641668437876709099443007769122075751192406238913142500840803359426335025162227129671221007979250883376938387049143141085523867825102242993145106452365443071 rfl
  have hInt119 : (302140903983739477201969188646185703182703497969477309948256233977050012790864033825559997838932138508940496956987567783711696656871306597285838772409715536854610939503897 : Int) * 1099511627776 ≤ (565296551123 : Int) * 587669315331050363089007763258824968924510139685941762735687102939153988078241869738006114465509177943925948272632927567166217771872876745745594056704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584003633384604721420569886549725525916741017610190570329448189796653147274882443402980952238379506722917969021749550628779168628731791221877768954461006854893547634556928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) + ((q11EdgeS004G027082P06LogUp - q11EdgeS004G027082P06LogDown) / q11EdgeS004G027082P06LogDown)) + ((q11EdgeS004G027082P06LogK : Rat) * L2.hi))) = N3.frac (565296551123) 1099511627776 := root129_rup_cert (565296551123 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082P06LogPositive.lo = N3.frac (35331034445) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G027082P06LogPositive.hi = N3.frac (565296551123) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (565296551120 : Int) * 68719476736 = (35331034445 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) + ((q11EdgeS004G027082P06LogK : Rat) * L2.lo))) = q11EdgeS004G027082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (565296551123 : Int) * 1099511627776 = (565296551123 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082P06LogY * q11EdgeS004G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P06LogY) * q11EdgeS004G027082P06LogP6) / ((1 : Rat) - (q11EdgeS004G027082P06LogY ^ 2))))) + ((q11EdgeS004G027082P06LogUp - q11EdgeS004G027082P06LogDown) / q11EdgeS004G027082P06LogDown)) + ((q11EdgeS004G027082P06LogK : Rat) * L2.hi))) = q11EdgeS004G027082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082P06LogValue : QI := ⟨((35331034445 : Rat) / 68719476736), ((565296551123 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P06LogValue_exact : logI q11EdgeS004G027082P06LogArgument = q11EdgeS004G027082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P06LogArgument q11EdgeS004G027082P06LogK q11EdgeS004G027082P06LogPositive q11EdgeS004G027082P06LogValue q11EdgeS004G027082P06LogK_exact q11EdgeS004G027082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P06LogArgument = N3.frac (61882953710655721215378612986809118822095201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (61882953710655721215378612986809118822095201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61882953710655721215378612986809118822095200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P06LogPositive.lo = N3.frac (35331034445) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G027082P06LogPositive.hi = N3.frac (565296551123) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082P06LogValue.lo = N3.frac (35331034445) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G027082P06LogValue.hi = N3.frac (565296551123) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35331034445 : Int) * 68719476736 = (35331034445 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G027082P06LogPositive.lo = q11EdgeS004G027082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (565296551123 : Int) * 1099511627776 = (565296551123 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082P06LogPositive.hi = q11EdgeS004G027082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P06AtanMagnitude : Rat := ((5785932659363766167601 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082P06AtanReduced : Rat := ((5329722035150000000000 : Rat) / 5785932659363766167601)
def q11EdgeS004G027082P06AtanRatio : Rat := ((3961090162508701497197 : Rat) / 39132896742905064670404)
def q11EdgeS004G027082P06AtanDown : Rat := ((111294206533 : Rat) / 1099511627776)
def q11EdgeS004G027082P06AtanUp : Rat := ((55647103267 : Rat) / 549755813888)
def q11EdgeS004G027082P06AtanIndex : Nat := 3
theorem q11EdgeS004G027082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P06AtanArgument = q11EdgeS004G027082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P06AtanArgument = N3.frac (5785932659363766167601) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (5785932659363766167601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5785932659363766167601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P06AtanMagnitude = N3.frac (5785932659363766167601) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5785932659363766167601 : Int) * 5329722035150000000000 = (5785932659363766167601 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P06AtanArgument = q11EdgeS004G027082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P06AtanMagnitude = q11EdgeS004G027082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P06AtanMagnitude = N3.frac (5785932659363766167601) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (5785932659363766167601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456210624213766167600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5785932659363766167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5785932659363766167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (5785932659363766167601 : Int) = (5329722035150000000000 : Int) * 1 * (5785932659363766167601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082P06AtanMagnitude) = N3.frac (5329722035150000000000) (5785932659363766167601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082P06AtanReduced = N3.frac (5329722035150000000000) (5785932659363766167601) := rfl
  have hInt14 : (5785932659363766167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5785932659363766167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 5785932659363766167601 = (5329722035150000000000 : Int) * 5785932659363766167601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082P06AtanMagnitude) = q11EdgeS004G027082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082P06AtanIndex_exact : atIdx q11EdgeS004G027082P06AtanReduced = q11EdgeS004G027082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P06AtanReduced = N3.frac (5329722035150000000000) (5785932659363766167601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5785932659363766167601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5785932659363766167600 rfl
  have hInt12 : (1 : Int) * 5785932659363766167601 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36851843621836233832399 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5785932659363766167601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5785932659363766167600 rfl
  have hInt24 : (3 : Int) * 5785932659363766167601 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25279978303108701497197 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5785932659363766167601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5785932659363766167600 rfl
  have hInt36 : (5 : Int) * 5785932659363766167601 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13708112984381169161995 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G027082P06AtanIndex]
theorem q11EdgeS004G027082P06AtanRatio_exact : (q11EdgeS004G027082P06AtanReduced - (q11EdgeS004G027082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P06AtanReduced * ((q11EdgeS004G027082P06AtanIndex : Rat) / 4)) = q11EdgeS004G027082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P06AtanReduced = N3.frac (5329722035150000000000) (5785932659363766167601) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G027082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G027082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5785932659363766167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23143730637455064670404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 4 - (3 : Int) * 5785932659363766167601) * (23143730637455064670404 : Int) = (3961090162508701497197 : Int) * 5785932659363766167601 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082P06AtanReduced - ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3961090162508701497197) (23143730637455064670404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5785932659363766167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1928644219787922055867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (3 : Int) * (1928644219787922055867 : Int) = (1332430508787500000000 : Int) * 5785932659363766167601 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082P06AtanReduced * ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1332430508787500000000) (1928644219787922055867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1928644219787922055867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1928644219787922055867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1928644219787922055867 + (1332430508787500000000 : Int) * 1) * (1928644219787922055867 : Int) = (3261074728575422055867 : Int) * 1 * 1928644219787922055867 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P06AtanReduced * ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3261074728575422055867) (1928644219787922055867) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23143730637455064670404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1928644219787922055867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39132896742905064670404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3261074728575422055867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3961090162508701497197 : Int) * 1928644219787922055867 * (39132896742905064670404 : Int) = (3961090162508701497197 : Int) * 23143730637455064670404 * (3261074728575422055867 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P06AtanReduced - ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P06AtanReduced * ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3961090162508701497197) (39132896742905064670404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P06AtanRatio = N3.frac (3961090162508701497197) (39132896742905064670404) := rfl
  have hInt35 : (39132896742905064670404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39132896742905064670404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3961090162508701497197 : Int) * 39132896742905064670404 = (3961090162508701497197 : Int) * 39132896742905064670404 := rfl
  have hBridge38 : ((q11EdgeS004G027082P06AtanReduced - ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P06AtanReduced * ((q11EdgeS004G027082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P06AtanDown_exact : rdn q11EdgeS004G027082P06AtanRatio = q11EdgeS004G027082P06AtanDown := by
  have hBridge1 : q11EdgeS004G027082P06AtanRatio = N3.frac (3961090162508701497197) (39132896742905064670404) := rfl
  have hInt2 : 0 < (39132896742905064670404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111294206533 : Int) * 39132896742905064670404 ≤ (3961090162508701497197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8003481107497422794540 rfl
  have hInt4 : (3961090162508701497197 : Int) * 1099511627776 < ((111294206533 : Int)+1) * 39132896742905064670404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31129415635407641875863 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P06AtanRatio) = N3.frac (111294206533) 1099511627776 := root129_rdn_cert (111294206533 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111294206533 : Int) * 1099511627776 = (111294206533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P06AtanRatio) = q11EdgeS004G027082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P06AtanUp_exact : rup q11EdgeS004G027082P06AtanRatio = q11EdgeS004G027082P06AtanUp := by
  have hBridge1 : q11EdgeS004G027082P06AtanRatio = N3.frac (3961090162508701497197) (39132896742905064670404) := rfl
  have hInt2 : 0 < (39132896742905064670404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111294206534 : Int)-1) * 39132896742905064670404 < (3961090162508701497197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8003481107497422794539 rfl
  have hInt4 : (3961090162508701497197 : Int) * 1099511627776 ≤ (111294206534 : Int) * 39132896742905064670404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31129415635407641875864 rfl
  have hBridge5 : (rup q11EdgeS004G027082P06AtanRatio) = N3.frac (111294206534) 1099511627776 := root129_rup_cert (111294206534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P06AtanUp = N3.frac (55647103267) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111294206534 : Int) * 549755813888 = (55647103267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P06AtanRatio) = q11EdgeS004G027082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P06AtanH0 : Rat := ((8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G027082P06AtanH1 : Rat := ((2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G027082P06AtanH2 : Rat := ((1215534967378301925702665470038656524954799191299889269990165528126678568813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G027082P06AtanH3 : Rat := ((143545311315996652492195279323158424338553701389519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G027082P06AtanH4 : Rat := ((13186706412090630382847135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P06AtanP1 : Rat := ((12386400407810059880089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082P06AtanP2 : Rat := ((153422915062597217706513718601775805058647921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082P06AtanP3 : Rat := ((1900357657698762356055541464744362833185977264932373621497729144969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082P06AtanP4 : Rat := ((23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082P06AtanP5 : Rat := ((291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082P06AtanP6 : Rat := ((3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082P06AtanH6_exact : hsum (-q11EdgeS004G027082P06AtanDown ^ 2) 6 0 = q11EdgeS004G027082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge8 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (-12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P06AtanH5_exact : hsum (-q11EdgeS004G027082P06AtanDown ^ 2) 5 1 = q11EdgeS004G027082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge8 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (-12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12386400407810059880089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH6)) = q11EdgeS004G027082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P06AtanDown ^ 2) 5 0 q11EdgeS004G027082P06AtanH6 q11EdgeS004G027082P06AtanH5 q11EdgeS004G027082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fcbbf7ebf03f76db : q11EdgeS004G027082P06AtanH4 = N3.frac (13186706412090630382847135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanH4_exact : hsum (-q11EdgeS004G027082P06AtanDown ^ 2) 4 2 = q11EdgeS004G027082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge8 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (-12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P06AtanH4 = N3.frac (13186706412090630382847135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcbbf7ebf03f76db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12386400407810059880089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12386400407810059880089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH5) = N3.frac (-12386400407810059880089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12386400407810059880089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13186706412090630382847135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH5)) = N3.frac (13186706412090630382847135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13186706412090630382847135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13186706412090630382847135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH5)) = q11EdgeS004G027082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P06AtanDown ^ 2) 4 1 q11EdgeS004G027082P06AtanH5 q11EdgeS004G027082P06AtanH4 q11EdgeS004G027082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_44214ab9373ae737 : q11EdgeS004G027082P06AtanH3 = N3.frac (143545311315996652492195279323158424338553701389519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanH3_exact : hsum (-q11EdgeS004G027082P06AtanDown ^ 2) 3 3 = q11EdgeS004G027082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge8 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (-12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P06AtanH3 = N3.frac (143545311315996652492195279323158424338553701389519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44214ab9373ae737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P06AtanH4 = N3.frac (13186706412090630382847135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcbbf7ebf03f76db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12386400407810059880089 : Int) * (13186706412090630382847135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-163335825680390915709931302250513515340517195015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH4) = N3.frac (-163335825680390915709931302250513515340517195015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-163335825680390915709931302250513515340517195015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143545311315996652492195279323158424338553701389519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH4)) = N3.frac (143545311315996652492195279323158424338553701389519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143545311315996652492195279323158424338553701389519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143545311315996652492195279323158424338553701389519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH4)) = q11EdgeS004G027082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P06AtanDown ^ 2) 3 2 q11EdgeS004G027082P06AtanH4 q11EdgeS004G027082P06AtanH3 q11EdgeS004G027082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb2fb600f445076d : q11EdgeS004G027082P06AtanH2 = N3.frac (1215534967378301925702665470038656524954799191299889269990165528126678568813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanH2_exact : hsum (-q11EdgeS004G027082P06AtanDown ^ 2) 2 4 = q11EdgeS004G027082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge8 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (-12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P06AtanH2 = N3.frac (1215534967378301925702665470038656524954799191299889269990165528126678568813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb2fb600f445076d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P06AtanH3 = N3.frac (143545311315996652492195279323158424338553701389519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44214ab9373ae737
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12386400407810059880089 : Int) * (143545311315996652492195279323158424338553701389519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1778009702623682939711939595237201302729429846982933597621513873821387191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH3) = N3.frac (-1778009702623682939711939595237201302729429846982933597621513873821387191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1778009702623682939711939595237201302729429846982933597621513873821387191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215534967378301925702665470038656524954799191299889269990165528126678568813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH3)) = N3.frac (1215534967378301925702665470038656524954799191299889269990165528126678568813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215534967378301925702665470038656524954799191299889269990165528126678568813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215534967378301925702665470038656524954799191299889269990165528126678568813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH3)) = q11EdgeS004G027082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P06AtanDown ^ 2) 2 3 q11EdgeS004G027082P06AtanH3 q11EdgeS004G027082P06AtanH2 q11EdgeS004G027082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_60a72ef43a6c82fb : q11EdgeS004G027082P06AtanH1 = N3.frac (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanH1_exact : hsum (-q11EdgeS004G027082P06AtanDown ^ 2) 1 5 = q11EdgeS004G027082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge8 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (-12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P06AtanH1 = N3.frac (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60a72ef43a6c82fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P06AtanH2 = N3.frac (1215534967378301925702665470038656524954799191299889269990165528126678568813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb2fb600f445076d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12386400407810059880089 : Int) * (1215534967378301925702665470038656524954799191299889269990165528126678568813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15056102815641986805410833123706800464160525286519761381910581657672872606227079305145504915064357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH2) = N3.frac (-15056102815641986805410833123706800464160525286519761381910581657672872606227079305145504915064357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15056102815641986805410833123706800464160525286519761381910581657672872606227079305145504915064357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH2)) = N3.frac (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH2)) = q11EdgeS004G027082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P06AtanDown ^ 2) 1 4 q11EdgeS004G027082P06AtanH2 q11EdgeS004G027082P06AtanH1 q11EdgeS004G027082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48101d6c5fc2e479 : q11EdgeS004G027082P06AtanH0 = N3.frac (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanH0_exact : hsum (-q11EdgeS004G027082P06AtanDown ^ 2) 0 6 = q11EdgeS004G027082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge8 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (-12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P06AtanH0 = N3.frac (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48101d6c5fc2e479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P06AtanH1 = N3.frac (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60a72ef43a6c82fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12386400407810059880089 : Int) * (2452008923673009158360839237502125891901963198035414187906922475376990910670412755971375705496680923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30371564332137266628723142336525482055344093252121562381848137604558338628660205515589157186616309344507344787672873842147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH1) = N3.frac (-30371564332137266628723142336525482055344093252121562381848137604558338628660205515589157186616309344507344787672873842147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30371564332137266628723142336525482055344093252121562381848137604558338628660205515589157186616309344507344787672873842147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH1)) = N3.frac (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P06AtanDown ^ 2)) * q11EdgeS004G027082P06AtanH1)) = q11EdgeS004G027082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P06AtanDown ^ 2) 0 5 q11EdgeS004G027082P06AtanH1 q11EdgeS004G027082P06AtanH0 q11EdgeS004G027082P06AtanH1_exact hBridge33
theorem q11EdgeS004G027082P06AtanP0_exact : (q11EdgeS004G027082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_057fb8eb59e137cc : q11EdgeS004G027082P06AtanP1 = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanP1_exact : (q11EdgeS004G027082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P06AtanP1 = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_057fb8eb59e137cc
  have hBridge2 : q11EdgeS004G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge10 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12386400407810059880089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06AtanP0 * (q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12386400407810059880089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12386400407810059880089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P06AtanP0 * (q11EdgeS004G027082P06AtanDown ^ 2)) = q11EdgeS004G027082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06AtanDown ^ 2) 0 q11EdgeS004G027082P06AtanP0 q11EdgeS004G027082P06AtanP1 q11EdgeS004G027082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_588a86ae5bb64f20 : q11EdgeS004G027082P06AtanP2 = N3.frac (153422915062597217706513718601775805058647921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanP2_exact : (q11EdgeS004G027082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P06AtanP2 = N3.frac (153422915062597217706513718601775805058647921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_588a86ae5bb64f20
  have hBridge2 : q11EdgeS004G027082P06AtanP1 = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_057fb8eb59e137cc
  have hBridge3 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge10 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12386400407810059880089 : Int) * (12386400407810059880089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (153422915062597217706513718601775805058647921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06AtanP1 * (q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (153422915062597217706513718601775805058647921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153422915062597217706513718601775805058647921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (153422915062597217706513718601775805058647921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P06AtanP1 * (q11EdgeS004G027082P06AtanDown ^ 2)) = q11EdgeS004G027082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06AtanDown ^ 2) 1 q11EdgeS004G027082P06AtanP1 q11EdgeS004G027082P06AtanP2 q11EdgeS004G027082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25157472861d9ffa : q11EdgeS004G027082P06AtanP3 = N3.frac (1900357657698762356055541464744362833185977264932373621497729144969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanP3_exact : (q11EdgeS004G027082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P06AtanP3 = N3.frac (1900357657698762356055541464744362833185977264932373621497729144969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25157472861d9ffa
  have hBridge2 : q11EdgeS004G027082P06AtanP2 = N3.frac (153422915062597217706513718601775805058647921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_588a86ae5bb64f20
  have hBridge3 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge10 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153422915062597217706513718601775805058647921 : Int) * (12386400407810059880089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1900357657698762356055541464744362833185977264932373621497729144969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06AtanP2 * (q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (1900357657698762356055541464744362833185977264932373621497729144969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1900357657698762356055541464744362833185977264932373621497729144969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1900357657698762356055541464744362833185977264932373621497729144969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P06AtanP2 * (q11EdgeS004G027082P06AtanDown ^ 2)) = q11EdgeS004G027082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06AtanDown ^ 2) 2 q11EdgeS004G027082P06AtanP2 q11EdgeS004G027082P06AtanP3 q11EdgeS004G027082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_959f2881763cd4c7 : q11EdgeS004G027082P06AtanP4 = N3.frac (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanP4_exact : (q11EdgeS004G027082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P06AtanP4 = N3.frac (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_959f2881763cd4c7
  have hBridge2 : q11EdgeS004G027082P06AtanP3 = N3.frac (1900357657698762356055541464744362833185977264932373621497729144969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25157472861d9ffa
  have hBridge3 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge10 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1900357657698762356055541464744362833185977264932373621497729144969 : Int) * (12386400407810059880089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06AtanP3 * (q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P06AtanP3 * (q11EdgeS004G027082P06AtanDown ^ 2)) = q11EdgeS004G027082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06AtanDown ^ 2) 3 q11EdgeS004G027082P06AtanP3 q11EdgeS004G027082P06AtanP4 q11EdgeS004G027082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d75a39ae6ba49afe : q11EdgeS004G027082P06AtanP5 = N3.frac (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanP5_exact : (q11EdgeS004G027082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P06AtanP5 = N3.frac (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d75a39ae6ba49afe
  have hBridge2 : q11EdgeS004G027082P06AtanP4 = N3.frac (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_959f2881763cd4c7
  have hBridge3 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge10 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23538590866304920226764310055345010989885247878740440505862934991344380746142388637622241 : Int) * (12386400407810059880089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06AtanP4 * (q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P06AtanP4 * (q11EdgeS004G027082P06AtanDown ^ 2)) = q11EdgeS004G027082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06AtanDown ^ 2) 4 q11EdgeS004G027082P06AtanP4 q11EdgeS004G027082P06AtanP5 q11EdgeS004G027082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b02dc3d1677945f : q11EdgeS004G027082P06AtanP6 = N3.frac (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanP6_exact : (q11EdgeS004G027082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P06AtanP6 = N3.frac (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1b02dc3d1677945f
  have hBridge2 : q11EdgeS004G027082P06AtanP5 = N3.frac (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d75a39ae6ba49afe
  have hBridge3 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111294206533 : Int) * (111294206533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12386400407810059880089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P06AtanDown ^ 2) = (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanDown) := pow_two q11EdgeS004G027082P06AtanDown
  have hBridge10 : (q11EdgeS004G027082P06AtanDown ^ 2) = N3.frac (12386400407810059880089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291558411505673414577518976672003044342431703764517310017702466711536946771739077621120365123764395618539459449 : Int) * (12386400407810059880089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P06AtanP5 * (q11EdgeS004G027082P06AtanDown ^ 2)) = N3.frac (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P06AtanP5 * (q11EdgeS004G027082P06AtanDown ^ 2)) = q11EdgeS004G027082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P06AtanDown ^ 2) 5 q11EdgeS004G027082P06AtanP5 q11EdgeS004G027082P06AtanP6 q11EdgeS004G027082P06AtanP5_exact hBridge19
def q11EdgeS004G027082P06AtanSeries : QI := ⟨((15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227 : Rat) / (45045 * 2 ^ 520)), ((15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082P06AtanShifted : QI := ⟨((10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082P06AtanPositive : QI := ⟨((12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082P06AtanValue : QI := ⟨((908655447389 : Rat) / 1099511627776), ((908655447391 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c8f6c9faee11df12 : q11EdgeS004G027082P06AtanSeries.lo = N3.frac (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9af52c3b244e768 : q11EdgeS004G027082P06AtanSeries.hi = N3.frac (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanSeries_exact : atser q11EdgeS004G027082P06AtanRatio = q11EdgeS004G027082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P06AtanRatio q11EdgeS004G027082P06AtanDown q11EdgeS004G027082P06AtanUp q11EdgeS004G027082P06AtanH0 q11EdgeS004G027082P06AtanP6 q11EdgeS004G027082P06AtanSeries
    q11EdgeS004G027082P06AtanDown_exact q11EdgeS004G027082P06AtanUp_exact q11EdgeS004G027082P06AtanH0_exact q11EdgeS004G027082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P06AtanDown = N3.frac (111294206533) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P06AtanUp = N3.frac (55647103267) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G027082P06AtanH0 = N3.frac (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48101d6c5fc2e479
  have hBridge7 : q11EdgeS004G027082P06AtanP6 = N3.frac (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1b02dc3d1677945f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111294206533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111294206533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (111294206533 : Int) * (8917124263239000996529036788653910662497086478901137909576386532808785671659694533876131991929061276580897146097897190705693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (992424269433346836448295436488003404330081600093584989397110241322260773138625168344901398948921634800607003060249644979399884760892369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanH0) = N3.frac (992424269433346836448295436488003404330081600093584989397110241322260773138625168344901398948921634800607003060249644979399884760892369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111294206533 : Int) * (3611359227174326436995285909856182220786379877261993816767971872926590087740633380398858015236744141607578661223695227249571818010961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (401923359693994752474115361998918764407081967733391530394743620165026748372436642774344457865100663386551658160273575134960215449528182791808213 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanP6) = N3.frac (401923359693994752474115361998918764407081967733391530394743620165026748372436642774344457865100663386551658160273575134960215449528182791808213) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (401923359693994752474115361998918764407081967733391530394743620165026748372436642774344457865100663386551658160273575134960215449528182791808213 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (401923359693994752474115361998918764407081967733391530394743620165026748372436642774344457865100663386551658160273575134960215449528182791808213 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanP6) / (13 : Rat)) = N3.frac (401923359693994752474115361998918764407081967733391530394743620165026748372436642774344457865100663386551658160273575134960215449528182791808213) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((992424269433346836448295436488003404330081600093584989397110241322260773138625168344901398948921634800607003060249644979399884760892369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (401923359693994752474115361998918764407081967733391530394743620165026748372436642774344457865100663386551658160273575134960215449528182791808213 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanH0) - ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanP6) / (13 : Rat))) = N3.frac (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((992424269433346836448295436488003404330081600093584989397110241322260773138625168344901398948921634800607003060249644979399884760892369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (401923359693994752474115361998918764407081967733391530394743620165026748372436642774344457865100663386551658160273575134960215449528182791808213 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15596975203293451862419998639480405494398174964117449568973433986937457800003646907539141049364566839053498388732301388475240630274955649111127402823028377880317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanH0) + ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanP6) / (13 : Rat))) = N3.frac (15596975203293451862419998639480405494398174964117449568973433986937457800003646907539141049364566839053498388732301388475240630274955649111127402823028377880317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55647103267 : Int) * 1099511627776 - (111294206533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G027082P06AtanUp - q11EdgeS004G027082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15596975203293451862419998639480405494398174964117449568973433986937457800003646907539141049364566839053498388732301388475240630274955649111127402823028377880317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanH0) + ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P06AtanUp - q11EdgeS004G027082P06AtanDown)) = N3.frac (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082P06AtanSeries.lo = N3.frac (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8f6c9faee11df12
  have hBridge52 : q11EdgeS004G027082P06AtanSeries.hi = N3.frac (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9af52c3b244e768
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanH0) - ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanP6) / (13 : Rat))) = q11EdgeS004G027082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanH0) + ((q11EdgeS004G027082P06AtanDown * q11EdgeS004G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P06AtanUp - q11EdgeS004G027082P06AtanDown)) = q11EdgeS004G027082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f94d1b76da041f6e : q11EdgeS004G027082P06AtanShifted.lo = N3.frac (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7cff2f7b7f677551 : q11EdgeS004G027082P06AtanShifted.hi = N3.frac (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanShifted_exact : atanS q11EdgeS004G027082P06AtanReduced = q11EdgeS004G027082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P06AtanReduced q11EdgeS004G027082P06AtanRatio q11EdgeS004G027082P06AtanIndex q11EdgeS004G027082P06AtanSeries q11EdgeS004G027082P06AtanShifted
    q11EdgeS004G027082P06AtanIndex_exact q11EdgeS004G027082P06AtanRatio_exact q11EdgeS004G027082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P06AtanSeries.lo = N3.frac (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8f6c9faee11df12
  have hBridge9 : q11EdgeS004G027082P06AtanSeries.hi = N3.frac (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9af52c3b244e768
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15596975203290666533537319255845759874939522457080108490937041583631822226715903272172920063430140631960493241135032585484189934399270374818062172516281146964227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G027082P06AtanSeries.lo) = N3.frac (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15596975203434071025868982509542989541614208140359895172309777612427908525249971777514277391722886027465993384573195792587604391603281103175600943634650218858237 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G027082P06AtanSeries.hi) = N3.frac (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P06AtanShifted.lo = N3.frac (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f94d1b76da041f6e
  have hBridge21 : q11EdgeS004G027082P06AtanShifted.hi = N3.frac (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cff2f7b7f677551
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G027082P06AtanSeries.lo) = q11EdgeS004G027082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G027082P06AtanSeries.hi) = q11EdgeS004G027082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9784d87cf1182333 : q11EdgeS004G027082P06AtanPositive.lo = N3.frac (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50f3d49705847f3a : q11EdgeS004G027082P06AtanPositive.hi = N3.frac (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P06AtanPositive_exact : atanP q11EdgeS004G027082P06AtanMagnitude = q11EdgeS004G027082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P06AtanMagnitude q11EdgeS004G027082P06AtanReduced q11EdgeS004G027082P06AtanShifted q11EdgeS004G027082P06AtanPositive
    q11EdgeS004G027082P06AtanReduced_exact q11EdgeS004G027082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P06AtanMagnitude = N3.frac (5785932659363766167601) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (5785932659363766167601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456210624213766167600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082P06AtanShifted.lo = N3.frac (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f94d1b76da041f6e
  have hBridge24 : q11EdgeS004G027082P06AtanShifted.hi = N3.frac (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cff2f7b7f677551
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10975859589325755344010261729861830023802509772738770412860963634038001582285079014573605770056824539179318735208389813021245515752302849294298436326103050810203686589245576301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P06AtanShifted.hi) = N3.frac (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10975859589312079225876118314506384035721496518189067066598157038679766805347865564275214072684309899902868531031967615935112454021219422248220722255487979513103743566309075859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P06AtanShifted.lo) = N3.frac (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082P06AtanPositive.lo = N3.frac (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9784d87cf1182333
  have hBridge46 : q11EdgeS004G027082P06AtanPositive.hi = N3.frac (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50f3d49705847f3a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P06AtanShifted.hi) = q11EdgeS004G027082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P06AtanShifted.lo) = q11EdgeS004G027082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082P06AtanValue_exact : atanI q11EdgeS004G027082P06AtanArgument = q11EdgeS004G027082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P06AtanArgument q11EdgeS004G027082P06AtanMagnitude q11EdgeS004G027082P06AtanPositive q11EdgeS004G027082P06AtanValue
    q11EdgeS004G027082P06AtanMagnitude_exact q11EdgeS004G027082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P06AtanArgument = N3.frac (5785932659363766167601) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (5785932659363766167601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5785932659363766167601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P06AtanPositive.lo = N3.frac (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9784d87cf1182333
  have hBridge10 : q11EdgeS004G027082P06AtanPositive.hi = N3.frac (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50f3d49705847f3a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (908655447389 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5258944526403515744095781875757237386891851549916117443176523251834746425079493527181427081048662312229800127440338329890939447029592688791098751714016440143018649228970819584 rfl
  have hInt13 : (12185513389134741585962706898003568433126923041193156145026818692634615571899622638035000177643062812307358090789463281388983699707429246112805335652511893333281233142900435859 : Int) * 1099511627776 < ((908655447389 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9486043466864655309378631113602682994268012546484867901050962715754288260825363005290263049833372963656368941212256009970079685081348064217619600812327751856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P06AtanPositive.lo) = N3.frac (908655447389) 1099511627776 := root129_rdn_cert (908655447389 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((908655447391 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5551007525525671981599173293281177906593772733961980725114256615662950133640654616145758670814328975589059920907465739098931050738069227549352742376881735977612876039151681535 rfl
  have hInt17 : (12185513389148417704170575253325355276475308360689659093195424608474855275557973518171337048445101734246166745620295654854547606781775644858188145383681668395424767928468657261 : Int) * 1099511627776 ≤ (908655447391 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9193980467742499071875239696078742474566091362439004619113229351926084552264201916325931460067706300297109147745128600762088081372871525459365610149462456022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G027082P06AtanPositive.hi) = N3.frac (908655447391) 1099511627776 := root129_rup_cert (908655447391 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P06AtanValue.lo = N3.frac (908655447389) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G027082P06AtanValue.hi = N3.frac (908655447391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (908655447389 : Int) * 1099511627776 = (908655447389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P06AtanPositive.lo) = q11EdgeS004G027082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (908655447391 : Int) * 1099511627776 = (908655447391 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P06AtanPositive.hi) = q11EdgeS004G027082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P06 : EV := ⟨⟨((9580629337 : Rat) / 549755813888), ((19161258679 : Rat) / 1099511627776)⟩, ⟨((35331034445 : Rat) / 137438953472), ((565296551123 : Rat) / 2199023255552)⟩, ⟨((908655447389 : Rat) / 1099511627776), ((908655447391 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G027082P06AtU_exact : edge q11EdgeS004G027082P06U q11EdgeS004G027082Y = q11EdgeS004G027082P06 := by
  refine q11Edge082_exact q11EdgeS004G027082P06U q11EdgeS004G027082Y q11EdgeS004G027082P06LogArgument q11EdgeS004G027082P06AtanArgument q11EdgeS004G027082P06LogValue q11EdgeS004G027082P06AtanValue q11EdgeS004G027082P06
    q11EdgeS004G027082P06LogArgument_exact q11EdgeS004G027082P06AtanArgument_exact q11EdgeS004G027082P06LogValue_exact q11EdgeS004G027082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P06U = N3.frac (5785932659363766167601) (6083348409525503245000) := rfl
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
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (5785932659363766167601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5785932659363766167601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P06LogValue.lo = N3.frac (35331034445) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G027082P06LogValue.hi = N3.frac (565296551123) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (35331034445 : Int) * (137438953472 : Int) = (35331034445 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.lo) = N3.frac (35331034445) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (565296551123 : Int) * (2199023255552 : Int) = (565296551123 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.hi) = N3.frac (565296551123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P06AtanValue.lo = N3.frac (908655447389) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G027082P06AtanValue.hi = N3.frac (908655447391) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((35331034445 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-102107919027 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.lo) - (1 : Rat)) = N3.frac (-102107919027) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (836089039010740842086940016640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5785932659363766167601 : Int) * (-102107919027 : Int) * (836089039010740842086940016640000 : Int) = (-590789543477990209179165018844227 : Int) * 6083348409525503245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.lo) - (1 : Rat))) = N3.frac (-590789543477990209179165018844227) (836089039010740842086940016640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (908655447389 : Int) * (10451112987634260526086750208 : Int) = (7567001500481616927692734375 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.lo) = N3.frac (7567001500481616927692734375) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (836089039010740842086940016640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (836089039010740842086940016640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-590789543477990209179165018844227 : Int) * 10451112987634260526086750208 + (7567001500481616927692734375 : Int) * 836089039010740842086940016640000) * (836089039010740842086940016640000 : Int) = (14570576560539145036253731155773 : Int) * 836089039010740842086940016640000 * 10451112987634260526086750208 := rfl
  have hBridge57 : ((q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.lo)) = N3.frac (14570576560539145036253731155773) (836089039010740842086940016640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((565296551123 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1633726704429 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1633726704429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5785932659363766167601 : Int) * (-1633726704429 : Int) * (13377424624171853473391040266240000 : Int) = (-9452632695630485548888549003004829 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9452632695630485548888549003004829) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (908655447391 : Int) * (10451112987634260526086750208 : Int) = (7567001500498272309052578125 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.hi) = N3.frac (7567001500498272309052578125) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9452632695630485548888549003004829 : Int) * 10451112987634260526086750208 + (7567001500498272309052578125 : Int) * 13377424624171853473391040266240000) * (13377424624171853473391040266240000 : Int) = (233129225007303006698750996995171 : Int) * 13377424624171853473391040266240000 * 10451112987634260526086750208 := rfl
  have hBridge77 : ((q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.hi)) = N3.frac (233129225007303006698750996995171) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (836089039010740842086940016640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (19161258674 : Int) * 836089039010740842086940016640000 ≤ (14570576560539145036253731155773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732344427374246820076552714190848 rfl
  have hInt80 : (14570576560539145036253731155773 : Int) * 1099511627776 < ((19161258674 : Int)+1) * 836089039010740842086940016640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103744611636494022010387302449151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.lo))) = N3.frac (19161258674) 1099511627776 := root129_rdn_cert (19161258674 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((19161258679 : Int)-1) * 13377424624171853473391040266240000 < (233129225007303006698750996995171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733278452644228383324720590749695 rfl
  have hInt84 : (233129225007303006698750996995171 : Int) * 1099511627776 ≤ (19161258679 : Int) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12644146171527625090066319675490304 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.hi))) = N3.frac (19161258679) 1099511627776 := root129_rup_cert (19161258679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P06.g.lo = N3.frac (9580629337) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (19161258674 : Int) * 549755813888 = (9580629337 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.lo))) = q11EdgeS004G027082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P06.g.hi = N3.frac (19161258679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19161258679 : Int) * 1099511627776 = (19161258679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P06AtanValue.hi))) = q11EdgeS004G027082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P06.l.lo = N3.frac (35331034445) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (35331034445 : Int) * 137438953472 = (35331034445 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.lo) = q11EdgeS004G027082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P06.l.hi = N3.frac (565296551123) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (565296551123 : Int) * 2199023255552 = (565296551123 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P06LogValue.hi) = q11EdgeS004G027082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P06.a.lo = N3.frac (908655447389) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (908655447389 : Int) * 1099511627776 = (908655447389 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G027082P06AtanValue.lo = q11EdgeS004G027082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P06.a.hi = N3.frac (908655447391) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (908655447391 : Int) * 1099511627776 = (908655447391 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G027082P06AtanValue.hi = q11EdgeS004G027082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P06_exact : edge (q11EdgeS004G027082X - pinnedEdge 6) q11EdgeS004G027082Y = q11EdgeS004G027082P06 := by
  rw [q11EdgeS004G027082P06U_exact]
  exact q11EdgeS004G027082P06AtU_exact

end Li2Lean.P0.Q11Data
end
