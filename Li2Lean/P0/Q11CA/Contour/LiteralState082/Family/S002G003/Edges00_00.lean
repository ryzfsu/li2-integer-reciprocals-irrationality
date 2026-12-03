/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P00U : Rat := ((2693442553429576576599 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082P00LogArgument : Rat := ((7288332987150841777702782269656516514406801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082P00AtanArgument : Rat := ((897814184476525525533 : Rat) / 61192046075000000000)
theorem q11EdgeS002G003082P00U_exact : q11EdgeS002G003082X - pinnedEdge 0 = q11EdgeS002G003082P00U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (8 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (2693442553429576576599 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 0) = N3.frac (2693442553429576576599) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P00U = N3.frac (2693442553429576576599) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2693442553429576576599 : Int) * 1255141045903107005000 = (2693442553429576576599 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 0) = q11EdgeS002G003082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P00LogArgument_exact : q11EdgeS002G003082P00U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P00LogArgument := by
  have hBridge1 : q11EdgeS002G003082P00U = N3.frac (2693442553429576576599) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2693442553429576576599 : Int) * (2693442553429576576599 : Int) * (1575379045110745365820642712480070025000000 : Int) = (7254632788625237471552157269656516514406801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082P00U * q11EdgeS002G003082P00U) = N3.frac (7254632788625237471552157269656516514406801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00U ^ 2) = (q11EdgeS002G003082P00U * q11EdgeS002G003082P00U) := pow_two q11EdgeS002G003082P00U
  have hBridge8 : (q11EdgeS002G003082P00U ^ 2) = N3.frac (7254632788625237471552157269656516514406801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7254632788625237471552157269656516514406801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (7288332987150841777702782269656516514406801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P00U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (7288332987150841777702782269656516514406801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P00LogArgument = N3.frac (7288332987150841777702782269656516514406801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7288332987150841777702782269656516514406801 : Int) * 1575379045110745365820642712480070025000000 = (7288332987150841777702782269656516514406801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082P00U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P00AtanArgument_exact : q11EdgeS002G003082P00U / q11EdgeS002G003082Y = q11EdgeS002G003082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P00U = N3.frac (2693442553429576576599) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2693442553429576576599 : Int) * 251028209180621401 * (61192046075000000000 : Int) = (897814184476525525533 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P00U / q11EdgeS002G003082Y) = N3.frac (897814184476525525533) (61192046075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P00AtanArgument = N3.frac (897814184476525525533) (61192046075000000000) := rfl
  have hInt10 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897814184476525525533 : Int) * 61192046075000000000 = (897814184476525525533 : Int) * 61192046075000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P00U / q11EdgeS002G003082Y) = q11EdgeS002G003082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P00LogK : Int := 2
def q11EdgeS002G003082P00LogDown : Rat := ((635847519629 : Rat) / 549755813888)
def q11EdgeS002G003082P00LogUp : Rat := ((1271695039259 : Rat) / 1099511627776)
def q11EdgeS002G003082P00LogY : Rat := ((86091705741 : Rat) / 1185603333517)
theorem q11EdgeS002G003082P00LogK_exact : logRed q11EdgeS002G003082P00LogArgument = q11EdgeS002G003082P00LogK := by
  have hBridge1 : q11EdgeS002G003082P00LogArgument = N3.frac (7288332987150841777702782269656516514406801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-216507431418197238002536532611245135166799 : Int) * 7288332987150841777702782269656516514406801 + (1001649894522760650059319387782339088526387 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P00LogArgument.num = (7288332987150841777702782269656516514406801 : Int) ∧ q11EdgeS002G003082P00LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-216507431418197238002536532611245135166799) (1001649894522760650059319387782339088526387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7288332987150841777702782269656516514406801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7288332987150841777702782269656516514406801 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7288332987150841777702782269656516514406801 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7288332987150841777702782269656516514406801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (7288332987150841777702782269656516514406801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P00LogArgument / pow2z (2 : Int)) = N3.frac (7288332987150841777702782269656516514406801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6301516180442981463282570849920280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301516180442981463282570849920280099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7288332987150841777702782269656516514406801 : Int) * 3 ≤ (4 : Int) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3341065760319400520021936590711570856779597 rfl
  have hBridge42 : (q11EdgeS002G003082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6301516180442981463282570849920280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301516180442981463282570849920280099999999 rfl
  have hInt45 : (2 : Int) * 6301516180442981463282570849920280100000000 ≤ (7288332987150841777702782269656516514406801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9261966600566562406543205109128989343220403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7288332987150841777702782269656516514406801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G003082P00LogDown_exact : rdn (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK) = q11EdgeS002G003082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogArgument = N3.frac (7288332987150841777702782269656516514406801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7288332987150841777702782269656516514406801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (7288332987150841777702782269656516514406801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK) = N3.frac (7288332987150841777702782269656516514406801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6301516180442981463282570849920280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1271695039258 : Int) * 6301516180442981463282570849920280100000000 ≤ (7288332987150841777702782269656516514406801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379011670916452697611217221391356754904576 rfl
  have hInt18 : (7288332987150841777702782269656516514406801 : Int) * 1099511627776 < ((1271695039258 : Int)+1) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3922504509526528765671353628528923345095423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK)) = N3.frac (1271695039258) 1099511627776 := root129_rdn_cert (1271695039258 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P00LogDown = N3.frac (635847519629) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271695039258 : Int) * 549755813888 = (635847519629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK)) = q11EdgeS002G003082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P00LogUp_exact : rup (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK) = q11EdgeS002G003082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogArgument = N3.frac (7288332987150841777702782269656516514406801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7288332987150841777702782269656516514406801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (7288332987150841777702782269656516514406801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK) = N3.frac (7288332987150841777702782269656516514406801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6301516180442981463282570849920280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1271695039259 : Int)-1) * 6301516180442981463282570849920280100000000 < (7288332987150841777702782269656516514406801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379011670916452697611217221391356754904575 rfl
  have hInt18 : (7288332987150841777702782269656516514406801 : Int) * 1099511627776 ≤ (1271695039259 : Int) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3922504509526528765671353628528923345095424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK)) = N3.frac (1271695039259) 1099511627776 := root129_rup_cert (1271695039259 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P00LogUp = N3.frac (1271695039259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271695039259 : Int) * 1099511627776 = (1271695039259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P00LogArgument / pow2z q11EdgeS002G003082P00LogK)) = q11EdgeS002G003082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P00LogY_exact : logCoordinate q11EdgeS002G003082P00LogDown = q11EdgeS002G003082P00LogY := by
  have hBridge1 : q11EdgeS002G003082P00LogDown = N3.frac (635847519629) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((635847519629 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (86091705741 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P00LogDown - (1 : Rat)) = N3.frac (86091705741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((635847519629 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1185603333517 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P00LogDown + (1 : Rat)) = N3.frac (1185603333517) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86091705741 : Int) * 549755813888 * (1185603333517 : Int) = (86091705741 : Int) * 549755813888 * (1185603333517 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P00LogDown - (1 : Rat)) / (q11EdgeS002G003082P00LogDown + (1 : Rat))) = N3.frac (86091705741) (1185603333517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P00LogDown = ((q11EdgeS002G003082P00LogDown - (1 : Rat)) / (q11EdgeS002G003082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P00LogDown = N3.frac (86091705741) (1185603333517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt23 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86091705741 : Int) * 1185603333517 = (86091705741 : Int) * 1185603333517 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P00LogDown = q11EdgeS002G003082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P00LogH0 : Rat := ((2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828 : Rat) / 2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865)
def q11EdgeS002G003082P00LogH1 : Rat := ((1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369 : Rat) / 4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355)
def q11EdgeS002G003082P00LogH2 : Rat := ((214667610064134485065532198037052557869754914836104932207147934287602395488 : Rat) / 1069294172207775617878148359102107067829173226603862739226357097413331659065)
def q11EdgeS002G003082P00LogH3 : Rat := ((21824053775129407379986686160074664625543622512935 : Rat) / 152141737629920876900046624461348600544093047465117)
def q11EdgeS002G003082P00LogH4 : Rat := ((15528913945089404482713908 : Rat) / 139159871180215650823339611)
def q11EdgeS002G003082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P00LogP1 : Rat := ((7411781797394932359081 : Rat) / 1405655264446622735589289)
def q11EdgeS002G003082P00LogP2 : Rat := ((54934509412194854149321618465363283923164561 : Rat) / 1975866722466504894805800317679851955118091525521)
def q11EdgeS002G003082P00LogP3 : Rat := ((407162596910126405198127404019398970990172772462752697818705728441 : Rat) / 2777387460279936669813372361304174202153696692477565556432096356917744569)
def q11EdgeS002G003082P00LogP4 : Rat := ((3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721 : Rat) / 3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441)
def q11EdgeS002G003082P00LogP5 : Rat := ((22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401 : Rat) / 5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449)
def q11EdgeS002G003082P00LogP6 : Rat := ((165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481 : Rat) / 7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761)
theorem q11EdgeS002G003082P00LogH6_exact : hsum (q11EdgeS002G003082P00LogY ^ 2) 6 0 = q11EdgeS002G003082P00LogH6 := by
  have hBridge1 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt2 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge6 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge8 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P00LogH5_exact : hsum (q11EdgeS002G003082P00LogY ^ 2) 5 1 = q11EdgeS002G003082P00LogH5 := by
  have hBridge1 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt2 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge6 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge8 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7411781797394932359081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1405655264446622735589289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH6)) = q11EdgeS002G003082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 5 0 q11EdgeS002G003082P00LogH6 q11EdgeS002G003082P00LogH5 q11EdgeS002G003082P00LogH6_exact hBridge32
theorem q11EdgeS002G003082P00LogH4_exact : hsum (q11EdgeS002G003082P00LogY ^ 2) 4 2 = q11EdgeS002G003082P00LogH4 := by
  have hBridge1 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt2 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge6 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge8 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogH4 = N3.frac (15528913945089404482713908) (139159871180215650823339611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15462207908912850091482179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7411781797394932359081 : Int) * (1 : Int) * (15462207908912850091482179 : Int) = (7411781797394932359081 : Int) * 1405655264446622735589289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH5) = N3.frac (7411781797394932359081) (15462207908912850091482179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15462207908912850091482179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139159871180215650823339611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15462207908912850091482179 + (7411781797394932359081 : Int) * 9) * (139159871180215650823339611 : Int) = (15528913945089404482713908 : Int) * 9 * 15462207908912850091482179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH5)) = N3.frac (15528913945089404482713908) (139159871180215650823339611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139159871180215650823339611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139159871180215650823339611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15528913945089404482713908 : Int) * 139159871180215650823339611 = (15528913945089404482713908 : Int) * 139159871180215650823339611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH5)) = q11EdgeS002G003082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 4 1 q11EdgeS002G003082P00LogH5 q11EdgeS002G003082P00LogH4 q11EdgeS002G003082P00LogH5_exact hBridge32
theorem q11EdgeS002G003082P00LogH3_exact : hsum (q11EdgeS002G003082P00LogY ^ 2) 3 3 = q11EdgeS002G003082P00LogH3 := by
  have hBridge1 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt2 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge6 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge8 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogH3 = N3.frac (21824053775129407379986686160074664625543622512935) (152141737629920876900046624461348600544093047465117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P00LogH4 = N3.frac (15528913945089404482713908) (139159871180215650823339611) := rfl
  have hInt19 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139159871180215650823339611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21734533947131553842863803494478371506299006780731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7411781797394932359081 : Int) * (15528913945089404482713908 : Int) * (21734533947131553842863803494478371506299006780731 : Int) = (12788546856836219588983237942327588463516533172 : Int) * 1405655264446622735589289 * 139159871180215650823339611 := rfl
  have hBridge23 : ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH4) = N3.frac (12788546856836219588983237942327588463516533172) (21734533947131553842863803494478371506299006780731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21734533947131553842863803494478371506299006780731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152141737629920876900046624461348600544093047465117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21734533947131553842863803494478371506299006780731 + (12788546856836219588983237942327588463516533172 : Int) * 7) * (152141737629920876900046624461348600544093047465117 : Int) = (21824053775129407379986686160074664625543622512935 : Int) * 7 * 21734533947131553842863803494478371506299006780731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH4)) = N3.frac (21824053775129407379986686160074664625543622512935) (152141737629920876900046624461348600544093047465117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152141737629920876900046624461348600544093047465117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152141737629920876900046624461348600544093047465117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21824053775129407379986686160074664625543622512935 : Int) * 152141737629920876900046624461348600544093047465117 = (21824053775129407379986686160074664625543622512935 : Int) * 152141737629920876900046624461348600544093047465117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH4)) = q11EdgeS002G003082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 3 2 q11EdgeS002G003082P00LogH4 q11EdgeS002G003082P00LogH3 q11EdgeS002G003082P00LogH4_exact hBridge32
theorem q11EdgeS002G003082P00LogH2_exact : hsum (q11EdgeS002G003082P00LogY ^ 2) 2 4 = q11EdgeS002G003082P00LogH2 := by
  have hBridge1 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt2 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge6 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge8 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogH2 = N3.frac (214667610064134485065532198037052557869754914836104932207147934287602395488) (1069294172207775617878148359102107067829173226603862739226357097413331659065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P00LogH3 = N3.frac (21824053775129407379986686160074664625543622512935) (152141737629920876900046624461348600544093047465117) := rfl
  have hInt19 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152141737629920876900046624461348600544093047465117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213858834441555123575629671820421413565834645320772547845271419482666331813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7411781797394932359081 : Int) * (21824053775129407379986686160074664625543622512935 : Int) * (213858834441555123575629671820421413565834645320772547845271419482666331813 : Int) = (161755124515872297980505243326228860784053903066476872375302960987212735 : Int) * 1405655264446622735589289 * 152141737629920876900046624461348600544093047465117 := rfl
  have hBridge23 : ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH3) = N3.frac (161755124515872297980505243326228860784053903066476872375302960987212735) (213858834441555123575629671820421413565834645320772547845271419482666331813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213858834441555123575629671820421413565834645320772547845271419482666331813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1069294172207775617878148359102107067829173226603862739226357097413331659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213858834441555123575629671820421413565834645320772547845271419482666331813 + (161755124515872297980505243326228860784053903066476872375302960987212735 : Int) * 5) * (1069294172207775617878148359102107067829173226603862739226357097413331659065 : Int) = (214667610064134485065532198037052557869754914836104932207147934287602395488 : Int) * 5 * 213858834441555123575629671820421413565834645320772547845271419482666331813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH3)) = N3.frac (214667610064134485065532198037052557869754914836104932207147934287602395488) (1069294172207775617878148359102107067829173226603862739226357097413331659065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1069294172207775617878148359102107067829173226603862739226357097413331659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1069294172207775617878148359102107067829173226603862739226357097413331659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214667610064134485065532198037052557869754914836104932207147934287602395488 : Int) * 1069294172207775617878148359102107067829173226603862739226357097413331659065 = (214667610064134485065532198037052557869754914836104932207147934287602395488 : Int) * 1069294172207775617878148359102107067829173226603862739226357097413331659065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH3)) = q11EdgeS002G003082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 2 3 q11EdgeS002G003082P00LogH3 q11EdgeS002G003082P00LogH2 q11EdgeS002G003082P00LogH3_exact hBridge32
theorem q11EdgeS002G003082P00LogH1_exact : hsum (q11EdgeS002G003082P00LogY ^ 2) 1 5 = q11EdgeS002G003082P00LogH1 := by
  have hBridge1 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt2 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge6 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge8 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogH1 = N3.frac (1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369) (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P00LogH2 = N3.frac (214667610064134485065532198037052557869754914836104932207147934287602395488) (1069294172207775617878148359102107067829173226603862739226357097413331659065) := rfl
  have hInt19 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1069294172207775617878148359102107067829173226603862739226357097413331659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1503058982405953387342392779714040516347423770027201933275565741212841491011934926771302642813754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7411781797394932359081 : Int) * (214667610064134485065532198037052557869754914836104932207147934287602395488 : Int) * (1503058982405953387342392779714040516347423770027201933275565741212841491011934926771302642813754785 : Int) = (1591069484763625164629588747423801073802875018761015355370375259988832107510512113117422590226528 : Int) * 1405655264446622735589289 * 1069294172207775617878148359102107067829173226603862739226357097413331659065 := rfl
  have hBridge23 : ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH2) = N3.frac (1591069484763625164629588747423801073802875018761015355370375259988832107510512113117422590226528) (1503058982405953387342392779714040516347423770027201933275565741212841491011934926771302642813754785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1503058982405953387342392779714040516347423770027201933275565741212841491011934926771302642813754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1503058982405953387342392779714040516347423770027201933275565741212841491011934926771302642813754785 + (1591069484763625164629588747423801073802875018761015355370375259988832107510512113117422590226528 : Int) * 3) * (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 : Int) = (1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369 : Int) * 3 * 1503058982405953387342392779714040516347423770027201933275565741212841491011934926771302642813754785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH2)) = N3.frac (1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369) (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369 : Int) * 4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 = (1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369 : Int) * 4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH2)) = q11EdgeS002G003082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 1 4 q11EdgeS002G003082P00LogH2 q11EdgeS002G003082P00LogH1 q11EdgeS002G003082P00LogH2_exact hBridge32
theorem q11EdgeS002G003082P00LogH0_exact : hsum (q11EdgeS002G003082P00LogY ^ 2) 0 6 = q11EdgeS002G003082P00LogH0 := by
  have hBridge1 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt2 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge6 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge8 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P00LogH0 = N3.frac (2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828) (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P00LogH1 = N3.frac (1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369) (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355) := rfl
  have hInt19 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7411781797394932359081 : Int) * (1507832190860244262836281545956311919568832395083484979341676866992807987334466463110654910584434369 : Int) * (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) = (3725241061914693307499448022327946709912277338993761590452859265022507121955226600896328157425047497693129624929061884963 : Int) * 1405655264446622735589289 * 4509176947217860162027178339142121549042271310081605799826697223638524473035804780313907928441264355 := rfl
  have hBridge23 : ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH1) = N3.frac (3725241061914693307499448022327946709912277338993761590452859265022507121955226600896328157425047497693129624929061884963) (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 + (3725241061914693307499448022327946709912277338993761590452859265022507121955226600896328157425047497693129624929061884963 : Int) * 1) * (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) = (2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828 : Int) * 1 * 2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH1)) = N3.frac (2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828) (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828 : Int) * 2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 = (2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828 : Int) * 2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P00LogY ^ 2) * q11EdgeS002G003082P00LogH1)) = q11EdgeS002G003082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 0 5 q11EdgeS002G003082P00LogH1 q11EdgeS002G003082P00LogH0 q11EdgeS002G003082P00LogH1_exact hBridge32
theorem q11EdgeS002G003082P00LogP0_exact : (q11EdgeS002G003082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P00LogP0 := by
  have hBridge1 : q11EdgeS002G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P00LogP1_exact : (q11EdgeS002G003082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P00LogP1 := by
  have hBridge1 : q11EdgeS002G003082P00LogP1 = N3.frac (7411781797394932359081) (1405655264446622735589289) := rfl
  have hBridge2 : q11EdgeS002G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt4 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge8 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge10 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7411781797394932359081 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1 * 1405655264446622735589289 := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogP0 * (q11EdgeS002G003082P00LogY ^ 2)) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7411781797394932359081 : Int) * 1405655264446622735589289 = (7411781797394932359081 : Int) * 1405655264446622735589289 := rfl
  have hBridge19 : (q11EdgeS002G003082P00LogP0 * (q11EdgeS002G003082P00LogY ^ 2)) = q11EdgeS002G003082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 0 q11EdgeS002G003082P00LogP0 q11EdgeS002G003082P00LogP1 q11EdgeS002G003082P00LogP0_exact hBridge19
theorem q11EdgeS002G003082P00LogP2_exact : (q11EdgeS002G003082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P00LogP2 := by
  have hBridge1 : q11EdgeS002G003082P00LogP2 = N3.frac (54934509412194854149321618465363283923164561) (1975866722466504894805800317679851955118091525521) := rfl
  have hBridge2 : q11EdgeS002G003082P00LogP1 = N3.frac (7411781797394932359081) (1405655264446622735589289) := rfl
  have hBridge3 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt4 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge8 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge10 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge9.trans hBridge8
  have hInt11 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1975866722466504894805800317679851955118091525521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7411781797394932359081 : Int) * (7411781797394932359081 : Int) * (1975866722466504894805800317679851955118091525521 : Int) = (54934509412194854149321618465363283923164561 : Int) * 1405655264446622735589289 * 1405655264446622735589289 := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogP1 * (q11EdgeS002G003082P00LogY ^ 2)) = N3.frac (54934509412194854149321618465363283923164561) (1975866722466504894805800317679851955118091525521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1975866722466504894805800317679851955118091525521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1975866722466504894805800317679851955118091525521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54934509412194854149321618465363283923164561 : Int) * 1975866722466504894805800317679851955118091525521 = (54934509412194854149321618465363283923164561 : Int) * 1975866722466504894805800317679851955118091525521 := rfl
  have hBridge19 : (q11EdgeS002G003082P00LogP1 * (q11EdgeS002G003082P00LogY ^ 2)) = q11EdgeS002G003082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 1 q11EdgeS002G003082P00LogP1 q11EdgeS002G003082P00LogP2 q11EdgeS002G003082P00LogP1_exact hBridge19
theorem q11EdgeS002G003082P00LogP3_exact : (q11EdgeS002G003082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P00LogP3 := by
  have hBridge1 : q11EdgeS002G003082P00LogP3 = N3.frac (407162596910126405198127404019398970990172772462752697818705728441) (2777387460279936669813372361304174202153696692477565556432096356917744569) := rfl
  have hBridge2 : q11EdgeS002G003082P00LogP2 = N3.frac (54934509412194854149321618465363283923164561) (1975866722466504894805800317679851955118091525521) := rfl
  have hBridge3 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt4 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge8 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge10 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge9.trans hBridge8
  have hInt11 : (1975866722466504894805800317679851955118091525521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2777387460279936669813372361304174202153696692477565556432096356917744569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54934509412194854149321618465363283923164561 : Int) * (7411781797394932359081 : Int) * (2777387460279936669813372361304174202153696692477565556432096356917744569 : Int) = (407162596910126405198127404019398970990172772462752697818705728441 : Int) * 1975866722466504894805800317679851955118091525521 * 1405655264446622735589289 := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogP2 * (q11EdgeS002G003082P00LogY ^ 2)) = N3.frac (407162596910126405198127404019398970990172772462752697818705728441) (2777387460279936669813372361304174202153696692477565556432096356917744569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2777387460279936669813372361304174202153696692477565556432096356917744569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2777387460279936669813372361304174202153696692477565556432096356917744569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407162596910126405198127404019398970990172772462752697818705728441 : Int) * 2777387460279936669813372361304174202153696692477565556432096356917744569 = (407162596910126405198127404019398970990172772462752697818705728441 : Int) * 2777387460279936669813372361304174202153696692477565556432096356917744569 := rfl
  have hBridge19 : (q11EdgeS002G003082P00LogP2 * (q11EdgeS002G003082P00LogY ^ 2)) = q11EdgeS002G003082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 2 q11EdgeS002G003082P00LogP2 q11EdgeS002G003082P00LogP3 q11EdgeS002G003082P00LogP2_exact hBridge19
theorem q11EdgeS002G003082P00LogP4_exact : (q11EdgeS002G003082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P00LogP4 := by
  have hBridge1 : q11EdgeS002G003082P00LogP4 = N3.frac (3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721) (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441) := rfl
  have hBridge2 : q11EdgeS002G003082P00LogP3 = N3.frac (407162596910126405198127404019398970990172772462752697818705728441) (2777387460279936669813372361304174202153696692477565556432096356917744569) := rfl
  have hBridge3 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt4 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge8 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge10 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge9.trans hBridge8
  have hInt11 : (2777387460279936669813372361304174202153696692477565556432096356917744569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407162596910126405198127404019398970990172772462752697818705728441 : Int) * (7411781797394932359081 : Int) * (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 : Int) = (3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721 : Int) * 2777387460279936669813372361304174202153696692477565556432096356917744569 * 1405655264446622735589289 := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogP3 * (q11EdgeS002G003082P00LogY ^ 2)) = N3.frac (3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721) (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721 : Int) * 3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 = (3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721 : Int) * 3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 := rfl
  have hBridge19 : (q11EdgeS002G003082P00LogP3 * (q11EdgeS002G003082P00LogY ^ 2)) = q11EdgeS002G003082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 3 q11EdgeS002G003082P00LogP3 q11EdgeS002G003082P00LogP4 q11EdgeS002G003082P00LogP3_exact hBridge19
theorem q11EdgeS002G003082P00LogP5_exact : (q11EdgeS002G003082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P00LogP5 := by
  have hBridge1 : q11EdgeS002G003082P00LogP5 = N3.frac (22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401) (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449) := rfl
  have hBridge2 : q11EdgeS002G003082P00LogP4 = N3.frac (3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721) (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441) := rfl
  have hBridge3 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt4 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge8 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge10 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge9.trans hBridge8
  have hInt11 : (3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3017800324358525019943789374140652484938469257925346121701813881311267564660332686322721 : Int) * (7411781797394932359081 : Int) * (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 : Int) = (22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401 : Int) * 3904049304950528278811409817439066276227074727343381644871599327825562314316714095509876994321441 * 1405655264446622735589289 := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogP4 * (q11EdgeS002G003082P00LogY ^ 2)) = N3.frac (22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401) (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401 : Int) * 5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 = (22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401 : Int) * 5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 := rfl
  have hBridge19 : (q11EdgeS002G003082P00LogP4 * (q11EdgeS002G003082P00LogY ^ 2)) = q11EdgeS002G003082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 4 q11EdgeS002G003082P00LogP4 q11EdgeS002G003082P00LogP5 q11EdgeS002G003082P00LogP4_exact hBridge19
theorem q11EdgeS002G003082P00LogP6_exact : (q11EdgeS002G003082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P00LogP6 := by
  have hBridge1 : q11EdgeS002G003082P00LogP6 = N3.frac (165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481) (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761) := rfl
  have hBridge2 : q11EdgeS002G003082P00LogP5 = N3.frac (22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401) (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449) := rfl
  have hBridge3 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hInt4 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge8 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge10 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge9.trans hBridge8
  have hInt11 : (5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22367277512253038445922759320617673917113711533916532854915503187011922913329026129428557269581363187420979401 : Int) * (7411781797394932359081 : Int) * (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 : Int) = (165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481 : Int) * 5487747458162888515144585163587088771186449005855240667301799232639669782621665871564515657251486265061765352667822645449 * 1405655264446622735589289 := rfl
  have hBridge15 : (q11EdgeS002G003082P00LogP5 * (q11EdgeS002G003082P00LogY ^ 2)) = N3.frac (165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481) (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481 : Int) * 7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 = (165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481 : Int) * 7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 := rfl
  have hBridge19 : (q11EdgeS002G003082P00LogP5 * (q11EdgeS002G003082P00LogY ^ 2)) = q11EdgeS002G003082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00LogY ^ 2) 5 q11EdgeS002G003082P00LogP5 q11EdgeS002G003082P00LogP6 q11EdgeS002G003082P00LogP5_exact hBridge19
def q11EdgeS002G003082P00LogPositive : QI := ⟨((1684208757705 : Rat) / 1099511627776), ((1684208757707 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P00LogPositive_exact : logPos q11EdgeS002G003082P00LogArgument q11EdgeS002G003082P00LogK = q11EdgeS002G003082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P00LogArgument q11EdgeS002G003082P00LogK q11EdgeS002G003082P00LogDown q11EdgeS002G003082P00LogUp q11EdgeS002G003082P00LogY q11EdgeS002G003082P00LogH0 q11EdgeS002G003082P00LogP6 q11EdgeS002G003082P00LogPositive
    q11EdgeS002G003082P00LogDown_exact q11EdgeS002G003082P00LogUp_exact q11EdgeS002G003082P00LogY_exact q11EdgeS002G003082P00LogH0_exact q11EdgeS002G003082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P00LogDown = N3.frac (635847519629) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G003082P00LogUp = N3.frac (1271695039259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P00LogY = N3.frac (86091705741) (1185603333517) := rfl
  have hBridge7 : q11EdgeS002G003082P00LogH0 = N3.frac (2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828) (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865) := rfl
  have hBridge8 : q11EdgeS002G003082P00LogP6 = N3.frac (165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481) (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (635847519629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635847519628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1185603333517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185603333516 rfl
  have hInt15 : (0 : Int) * 1185603333517 ≤ (86091705741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86091705741 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G003082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86091705741 : Int) * (2116508012454626771638164736003357123616695144593261418501645563831295373431296587153234856199247259546472790402040780382828 : Int) * (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 : Int) = (182213785006712491137853682977283969874544680063226509173131923005641913856301895261293856116170044734575588585755663950600433505415548 : Int) * 1185603333517 * 2112782771392712078330665287981029176906782867254267656911192704566272866309341360552338528041822212048779660777111718497865 := rfl
  have hBridge21 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0) = N3.frac (182213785006712491137853682977283969874544680063226509173131923005641913856301895261293856116170044734575588585755663950600433505415548) (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (182213785006712491137853682977283969874544680063226509173131923005641913856301895261293856116170044734575588585755663950600433505415548 : Int) * (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 : Int) = (364427570013424982275707365954567939749089360126453018346263846011283827712603790522587712232340089469151177171511327901200867010831096 : Int) * 1 * 2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) = N3.frac (364427570013424982275707365954567939749089360126453018346263846011283827712603790522587712232340089469151177171511327901200867010831096) (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9145603151872990638465857846711707990176453463291304141376879532585603489296573395525704101470933469025263033638994740516931311975560608739806990321762221437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86091705741 : Int) * (165781380322598076485564969757424627719745612728340026486036543958330480651546077173271097371102680043898794345123780536108436290481 : Int) * (9145603151872990638465857846711707990176453463291304141376879532585603489296573395525704101470933469025263033638994740516931311975560608739806990321762221437 : Int) = (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421 : Int) * 1185603333517 * 7713881104520236792746006412299806410056249014688138870796436717156096006459920908628151597571613011888132998773233020382517632849636221928995761 := rfl
  have hBridge31 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) = N3.frac (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421) (9145603151872990638465857846711707990176453463291304141376879532585603489296573395525704101470933469025263033638994740516931311975560608739806990321762221437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1185603333517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (86091705741 : Int) * (86091705741 : Int) * (1405655264446622735589289 : Int) = (7411781797394932359081 : Int) * 1185603333517 * 1185603333517 := rfl
  have hBridge36 : (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) = N3.frac (7411781797394932359081) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G003082P00LogY ^ 2) = (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogY) := pow_two q11EdgeS002G003082P00LogY
  have hBridge38 : (q11EdgeS002G003082P00LogY ^ 2) = N3.frac (7411781797394932359081) (1405655264446622735589289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1405655264446622735589289 - (7411781797394932359081 : Int) * 1) * (1405655264446622735589289 : Int) = (1398243482649227803230208 : Int) * 1 * 1405655264446622735589289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2)) = N3.frac (1398243482649227803230208) (1405655264446622735589289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9145603151872990638465857846711707990176453463291304141376879532585603489296573395525704101470933469025263033638994740516931311975560608739806990321762221437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1405655264446622735589289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9097379937631385259158128574396734781636823968965026463130028337707247918372930091147225616315658043649918824886510664993882488935125367215725048664806129664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1398243482649227803230208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421 : Int) * 1405655264446622735589289 * (9097379937631385259158128574396734781636823968965026463130028337707247918372930091147225616315658043649918824886510664993882488935125367215725048664806129664 : Int) = (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421 : Int) * 9145603151872990638465857846711707990176453463291304141376879532585603489296573395525704101470933469025263033638994740516931311975560608739806990321762221437 * (1398243482649227803230208 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))) = N3.frac (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421) (9097379937631385259158128574396734781636823968965026463130028337707247918372930091147225616315658043649918824886510664993882488935125367215725048664806129664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9097379937631385259158128574396734781636823968965026463130028337707247918372930091147225616315658043649918824886510664993882488935125367215725048664806129664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421 : Int) * (4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 : Int) = (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421 : Int) * 1 * 9097379937631385259158128574396734781636823968965026463130028337707247918372930091147225616315658043649918824886510664993882488935125367215725048664806129664 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2)))) = N3.frac (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421) (4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G003082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G003082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G003082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G003082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1271695039259 : Int) * 549755813888 - (635847519629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G003082P00LogUp - q11EdgeS002G003082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1271695039258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (635847519629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1271695039258 : Int) = (1 : Int) * 1099511627776 * (635847519629 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G003082P00LogUp - q11EdgeS002G003082P00LogDown) / q11EdgeS002G003082P00LogDown) = N3.frac (1) (1271695039258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((364427570013424982275707365954567939749089360126453018346263846011283827712603790522587712232340089469151177171511327901200867010831096 : Int) * 4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 - (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421 : Int) * 2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205) * (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) = (36397033904925403923565484380844298400652572548026195905476370340143573102819529137231429533112496658687360838184892507237435597352969878876909449741853739557 : Int) * 2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 * 4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) = N3.frac (36397033904925403923565484380844298400652572548026195905476370340143573102819529137231429533112496658687360838184892507237435597352969878876909449741853739557) (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G003082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((36397033904925403923565484380844298400652572548026195905476370340143573102819529137231429533112496658687360838184892507237435597352969878876909449741853739557 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760) * (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 : Int) = (36546450890424225111033219727096789912680880730578518631617965492862487907901636821177485849882526009110969567324957674236477816061573222539879908036098114946656314679762709 : Int) * 250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) + ((q11EdgeS002G003082P00LogK : Rat) * L2.lo)) = N3.frac (36546450890424225111033219727096789912680880730578518631617965492862487907901636821177485849882526009110969567324957674236477816061573222539879908036098114946656314679762709) (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((364427570013424982275707365954567939749089360126453018346263846011283827712603790522587712232340089469151177171511327901200867010831096 : Int) * 4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 + (14272401812069921253407870810493765199634811106383993731628004387833199105883998832704132385293130607035807965145071312136110722387735851351421 : Int) * 2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205) * (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) = (36397033904926973887764812072182173266441726862198155734698072579454052183302190789133076772984094113249743082551666446113601555197304851056372100685502395867 : Int) * 2504922296760485184788225986034666986797120482184763034878466934162144057944581597987536763196257396996088008029172108186193255847441205 * 4548689968815692629579064287198367390818411984482513231565014168853623959186465045573612808157829021824959412443255332496941244467562683607862524332403064832 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) = N3.frac (36397033904926973887764812072182173266441726862198155734698072579454052183302190789133076772984094113249743082551666446113601555197304851056372100685502395867) (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1271695039258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((36397033904926973887764812072182173266441726862198155734698072579454052183302190789133076772984094113249743082551666446113601555197304851056372100685502395867 : Int) * 1271695039258 + (1 : Int) * 250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760) * (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) = (36397033905123701830047920471976604302709178243785255094843541066115770543381620163123709128527132098411354455346112830285909296794837631172495908516502746587 : Int) * 250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 * 1271695039258 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) + ((q11EdgeS002G003082P00LogUp - q11EdgeS002G003082P00LogDown) / q11EdgeS002G003082P00LogDown)) = N3.frac (36397033905123701830047920471976604302709178243785255094843541066115770543381620163123709128527132098411354455346112830285909296794837631172495908516502746587) (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G003082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((36397033905123701830047920471976604302709178243785255094843541066115770543381620163123709128527132098411354455346112830285909296794837631172495908516502746587 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760) * (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 : Int) = (36546450890443136273121880156832167423830316037828625405219230069227508077735224714135762429827627422335866096146767587437735448775904452595712770476787287903777675236991211 : Int) * 250177948284863094626848535795910206495012659146538227736075779286949317755255577506548704448680596200372767684379043287331768445715947598432438838282168565760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) + ((q11EdgeS002G003082P00LogUp - q11EdgeS002G003082P00LogDown) / q11EdgeS002G003082P00LogDown)) + ((q11EdgeS002G003082P00LogK : Rat) * L2.hi)) = N3.frac (36546450890443136273121880156832167423830316037828625405219230069227508077735224714135762429827627422335866096146767587437735448775904452595712770476787287903777675236991211) (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684208757705 : Int) * 23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 ≤ (36546450890424225111033219727096789912680880730578518631617965492862487907901636821177485849882526009110969567324957674236477816061573222539879908036098114946656314679762709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23497785267631288812502838671467407051969152983088690897820523250665126774527878959784290056687706343460069605727500420328659533097630818939814502261159961975180338013405184 rfl
  have hInt114 : (36546450890424225111033219727096789912680880730578518631617965492862487907901636821177485849882526009110969567324957674236477816061573222539879908036098114946656314679762709 : Int) * 1099511627776 < ((1684208757705 : Int)+1) * 23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361043113417208828760029808824932892394694668062797190413021984677787592695438902397249903093997243153849431555352066027290674204076219790085747056216038024819661986594815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) + ((q11EdgeS002G003082P00LogK : Rat) * L2.lo))) = N3.frac (1684208757705) 1099511627776 := root129_rdn_cert (1684208757705 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684208757707 : Int)-1) * 23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 < (36546450890443136273121880156832167423830316037828625405219230069227508077735224714135762429827627422335866096146767587437735448775904452595712770476787287903777675236991211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20431999497821600300904570408954270565376898324067122740737362096122407632225291564659401669209998730886467682812698770051389287717049725765559066287490559433292975215476735 rfl
  have hInt118 : (36546450890443136273121880156832167423830316037828625405219230069227508077735224714135762429827627422335866096146767587437735448775904452595712770476787287903777675236991211 : Int) * 1099511627776 ≤ (1684208757707 : Int) * 23858828381048497641262868480292339944363847651151488088233545235342914367223317862181539959781703586613919037282852486355950207301707038729900249317376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3426828883226897340358298071338069378986949327084365347496183139220506734998026297522138290571704855727451354470153716304560919584657312964341183029885440566707024784523264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) + ((q11EdgeS002G003082P00LogUp - q11EdgeS002G003082P00LogDown) / q11EdgeS002G003082P00LogDown)) + ((q11EdgeS002G003082P00LogK : Rat) * L2.hi))) = N3.frac (1684208757707) 1099511627776 := root129_rup_cert (1684208757707 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G003082P00LogPositive.lo = N3.frac (1684208757705) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G003082P00LogPositive.hi = N3.frac (1684208757707) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684208757705 : Int) * 1099511627776 = (1684208757705 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) + ((q11EdgeS002G003082P00LogK : Rat) * L2.lo))) = q11EdgeS002G003082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684208757707 : Int) * 1099511627776 = (1684208757707 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P00LogY * q11EdgeS002G003082P00LogP6) / ((1 : Rat) - (q11EdgeS002G003082P00LogY ^ 2))))) + ((q11EdgeS002G003082P00LogUp - q11EdgeS002G003082P00LogDown) / q11EdgeS002G003082P00LogDown)) + ((q11EdgeS002G003082P00LogK : Rat) * L2.hi))) = q11EdgeS002G003082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G003082P00LogValue : QI := ⟨((1684208757705 : Rat) / 1099511627776), ((1684208757707 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P00LogValue_exact : logI q11EdgeS002G003082P00LogArgument = q11EdgeS002G003082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P00LogArgument q11EdgeS002G003082P00LogK q11EdgeS002G003082P00LogPositive q11EdgeS002G003082P00LogValue q11EdgeS002G003082P00LogK_exact q11EdgeS002G003082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P00LogArgument = N3.frac (7288332987150841777702782269656516514406801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (7288332987150841777702782269656516514406801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7288332987150841777702782269656516514406800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P00LogPositive.lo = N3.frac (1684208757705) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082P00LogPositive.hi = N3.frac (1684208757707) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082P00LogValue.lo = N3.frac (1684208757705) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082P00LogValue.hi = N3.frac (1684208757707) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1684208757705 : Int) * 1099511627776 = (1684208757705 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082P00LogPositive.lo = q11EdgeS002G003082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684208757707 : Int) * 1099511627776 = (1684208757707 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082P00LogPositive.hi = q11EdgeS002G003082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P00AtanMagnitude : Rat := ((897814184476525525533 : Rat) / 61192046075000000000)
def q11EdgeS002G003082P00AtanReduced : Rat := ((61192046075000000000 : Rat) / 897814184476525525533)
def q11EdgeS002G003082P00AtanRatio : Rat := ((61192046075000000000 : Rat) / 897814184476525525533)
def q11EdgeS002G003082P00AtanDown : Rat := ((74939076871 : Rat) / 1099511627776)
def q11EdgeS002G003082P00AtanUp : Rat := ((9367384609 : Rat) / 137438953472)
def q11EdgeS002G003082P00AtanIndex : Nat := 0
theorem q11EdgeS002G003082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P00AtanArgument = q11EdgeS002G003082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P00AtanArgument = N3.frac (897814184476525525533) (61192046075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (0 : Int) * 61192046075000000000 ≤ (897814184476525525533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897814184476525525533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P00AtanMagnitude = N3.frac (897814184476525525533) (61192046075000000000) := rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (897814184476525525533 : Int) * 61192046075000000000 = (897814184476525525533 : Int) * 61192046075000000000 := rfl
  have hBridge11 : q11EdgeS002G003082P00AtanArgument = q11EdgeS002G003082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P00AtanMagnitude = q11EdgeS002G003082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P00AtanMagnitude = N3.frac (897814184476525525533) (61192046075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (1 : Int) * 61192046075000000000 < (897814184476525525533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 836622138401525525532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 61192046075000000000 * (897814184476525525533 : Int) = (61192046075000000000 : Int) * 1 * (897814184476525525533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P00AtanMagnitude) = N3.frac (61192046075000000000) (897814184476525525533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P00AtanReduced = N3.frac (61192046075000000000) (897814184476525525533) := rfl
  have hInt14 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61192046075000000000 : Int) * 897814184476525525533 = (61192046075000000000 : Int) * 897814184476525525533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P00AtanMagnitude) = q11EdgeS002G003082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P00AtanIndex_exact : atIdx q11EdgeS002G003082P00AtanReduced = q11EdgeS002G003082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P00AtanReduced = N3.frac (61192046075000000000) (897814184476525525533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (897814184476525525533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897814184476525525532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (61192046075000000000 : Int) * 8 < (1 : Int) * 897814184476525525533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408277815876525525532 rfl
  have hBridge13 : q11EdgeS002G003082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P00AtanIndex]
theorem q11EdgeS002G003082P00AtanRatio_exact : (q11EdgeS002G003082P00AtanReduced - (q11EdgeS002G003082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P00AtanReduced * ((q11EdgeS002G003082P00AtanIndex : Rat) / 4)) = q11EdgeS002G003082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P00AtanReduced = N3.frac (61192046075000000000) (897814184476525525533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((61192046075000000000 : Int) * 1 - (0 : Int) * 897814184476525525533) * (897814184476525525533 : Int) = (61192046075000000000 : Int) * 897814184476525525533 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P00AtanReduced - ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (61192046075000000000) (897814184476525525533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61192046075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897814184476525525533 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P00AtanReduced * ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P00AtanReduced * ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (61192046075000000000 : Int) * 1 * (897814184476525525533 : Int) = (61192046075000000000 : Int) * 897814184476525525533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P00AtanReduced - ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P00AtanReduced * ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (61192046075000000000) (897814184476525525533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P00AtanRatio = N3.frac (61192046075000000000) (897814184476525525533) := rfl
  have hInt35 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (897814184476525525533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (61192046075000000000 : Int) * 897814184476525525533 = (61192046075000000000 : Int) * 897814184476525525533 := rfl
  have hBridge38 : ((q11EdgeS002G003082P00AtanReduced - ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P00AtanReduced * ((q11EdgeS002G003082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P00AtanDown_exact : rdn q11EdgeS002G003082P00AtanRatio = q11EdgeS002G003082P00AtanDown := by
  have hBridge1 : q11EdgeS002G003082P00AtanRatio = N3.frac (61192046075000000000) (897814184476525525533) := rfl
  have hInt2 : 0 < (897814184476525525533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74939076871 : Int) * 897814184476525525533 ≤ (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506720526288839752757 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 < ((74939076871 : Int)+1) * 897814184476525525533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391093658187685772775 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P00AtanRatio) = N3.frac (74939076871) 1099511627776 := root129_rdn_cert (74939076871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74939076871 : Int) * 1099511627776 = (74939076871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P00AtanRatio) = q11EdgeS002G003082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P00AtanUp_exact : rup q11EdgeS002G003082P00AtanRatio = q11EdgeS002G003082P00AtanUp := by
  have hBridge1 : q11EdgeS002G003082P00AtanRatio = N3.frac (61192046075000000000) (897814184476525525533) := rfl
  have hInt2 : 0 < (897814184476525525533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74939076872 : Int)-1) * 897814184476525525533 < (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506720526288839752756 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 ≤ (74939076872 : Int) * 897814184476525525533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391093658187685772776 rfl
  have hBridge5 : (rup q11EdgeS002G003082P00AtanRatio) = N3.frac (74939076872) 1099511627776 := root129_rup_cert (74939076872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P00AtanUp = N3.frac (9367384609) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74939076872 : Int) * 137438953472 = (9367384609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P00AtanRatio) = q11EdgeS002G003082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P00AtanH0 : Rat := ((8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G003082P00AtanH1 : Rat := ((2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G003082P00AtanH2 : Rat := ((1220376878866463292930200993525542338506795557084569809402343659624378054293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G003082P00AtanH3 : Rat := ((144167883320335144927076171215908978120186115011295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G003082P00AtanH4 : Rat := ((13247641228580422097412167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P00AtanP1 : Rat := ((5615865242277647150641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082P00AtanP2 : Rat := ((31537942419422176529727347780503066146710881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082P00AtanP3 : Rat := ((177112834646186806747116485188498317991611241040296425383680824721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082P00AtanP4 : Rat := ((994641812050788729731566905164438928140058253910676623504483800742354893646374603796161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082P00AtanP5 : Rat := ((5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082P00AtanP6 : Rat := ((31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082P00AtanH6_exact : hsum (-q11EdgeS002G003082P00AtanDown ^ 2) 6 0 = q11EdgeS002G003082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge8 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (-5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P00AtanH5_exact : hsum (-q11EdgeS002G003082P00AtanDown ^ 2) 5 1 = q11EdgeS002G003082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge8 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (-5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5615865242277647150641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH6)) = q11EdgeS002G003082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P00AtanDown ^ 2) 5 0 q11EdgeS002G003082P00AtanH6 q11EdgeS002G003082P00AtanH5 q11EdgeS002G003082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92b83b347207d353 : q11EdgeS002G003082P00AtanH4 = N3.frac (13247641228580422097412167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanH4_exact : hsum (-q11EdgeS002G003082P00AtanDown ^ 2) 4 2 = q11EdgeS002G003082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge8 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (-5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P00AtanH4 = N3.frac (13247641228580422097412167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92b83b347207d353
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5615865242277647150641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5615865242277647150641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH5) = N3.frac (-5615865242277647150641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5615865242277647150641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247641228580422097412167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH5)) = N3.frac (13247641228580422097412167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247641228580422097412167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247641228580422097412167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH5)) = q11EdgeS002G003082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P00AtanDown ^ 2) 4 1 q11EdgeS002G003082P00AtanH5 q11EdgeS002G003082P00AtanH4 q11EdgeS002G003082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a688d89d1bdc7d94 : q11EdgeS002G003082P00AtanH3 = N3.frac (144167883320335144927076171215908978120186115011295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanH3_exact : hsum (-q11EdgeS002G003082P00AtanDown ^ 2) 3 3 = q11EdgeS002G003082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge8 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (-5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P00AtanH3 = N3.frac (144167883320335144927076171215908978120186115011295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a688d89d1bdc7d94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P00AtanH4 = N3.frac (13247641228580422097412167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92b83b347207d353
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5615865242277647150641 : Int) * (13247641228580422097412167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-74396967917749139298375317571862975107315249047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH4) = N3.frac (-74396967917749139298375317571862975107315249047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-74396967917749139298375317571862975107315249047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144167883320335144927076171215908978120186115011295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH4)) = N3.frac (144167883320335144927076171215908978120186115011295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144167883320335144927076171215908978120186115011295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144167883320335144927076171215908978120186115011295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH4)) = q11EdgeS002G003082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P00AtanDown ^ 2) 3 2 q11EdgeS002G003082P00AtanH4 q11EdgeS002G003082P00AtanH3 q11EdgeS002G003082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6cb1c39101645830 : q11EdgeS002G003082P00AtanH2 = N3.frac (1220376878866463292930200993525542338506795557084569809402343659624378054293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanH2_exact : hsum (-q11EdgeS002G003082P00AtanDown ^ 2) 2 4 = q11EdgeS002G003082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge8 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (-5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P00AtanH2 = N3.frac (1220376878866463292930200993525542338506795557084569809402343659624378054293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cb1c39101645830
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P00AtanH3 = N3.frac (144167883320335144927076171215908978120186115011295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a688d89d1bdc7d94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5615865242277647150641 : Int) * (144167883320335144927076171215908978120186115011295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-809627404991409494204834897860038592330156690046825715185887574281490095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH3) = N3.frac (-809627404991409494204834897860038592330156690046825715185887574281490095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-809627404991409494204834897860038592330156690046825715185887574281490095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220376878866463292930200993525542338506795557084569809402343659624378054293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH3)) = N3.frac (1220376878866463292930200993525542338506795557084569809402343659624378054293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220376878866463292930200993525542338506795557084569809402343659624378054293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220376878866463292930200993525542338506795557084569809402343659624378054293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH3)) = q11EdgeS002G003082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P00AtanDown ^ 2) 2 3 q11EdgeS002G003082P00AtanH3 q11EdgeS002G003082P00AtanH2 q11EdgeS002G003082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_941e7a0afa7550bc : q11EdgeS002G003082P00AtanH1 = N3.frac (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanH1_exact : hsum (-q11EdgeS002G003082P00AtanDown ^ 2) 1 5 = q11EdgeS002G003082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge8 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (-5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P00AtanH1 = N3.frac (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_941e7a0afa7550bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P00AtanH2 = N3.frac (1220376878866463292930200993525542338506795557084569809402343659624378054293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cb1c39101645830
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5615865242277647150641 : Int) * (1220376878866463292930200993525542338506795557084569809402343659624378054293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6853472096505449729361010434829048683567505469171882128185235620071436659213828507022223047751813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH2) = N3.frac (-6853472096505449729361010434829048683567505469171882128185235620071436659213828507022223047751813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6853472096505449729361010434829048683567505469171882128185235620071436659213828507022223047751813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH2)) = N3.frac (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH2)) = q11EdgeS002G003082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P00AtanDown ^ 2) 1 4 q11EdgeS002G003082P00AtanH2 q11EdgeS002G003082P00AtanH1 q11EdgeS002G003082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fbdff2f86c67c837 : q11EdgeS002G003082P00AtanH0 = N3.frac (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanH0_exact : hsum (-q11EdgeS002G003082P00AtanDown ^ 2) 0 6 = q11EdgeS002G003082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge8 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (-5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P00AtanH0 = N3.frac (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fbdff2f86c67c837
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P00AtanH1 = N3.frac (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_941e7a0afa7550bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5615865242277647150641 : Int) * (2460211554392145695436889060191003643682556217852762067160647821414592346617426006769498987363993467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13816216556960714176854988118824888886855476850440816940865668773704115375787464769900580234188850284749121663631488862347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH1) = N3.frac (-13816216556960714176854988118824888886855476850440816940865668773704115375787464769900580234188850284749121663631488862347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13816216556960714176854988118824888886855476850440816940865668773704115375787464769900580234188850284749121663631488862347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH1)) = N3.frac (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P00AtanDown ^ 2)) * q11EdgeS002G003082P00AtanH1)) = q11EdgeS002G003082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P00AtanDown ^ 2) 0 5 q11EdgeS002G003082P00AtanH1 q11EdgeS002G003082P00AtanH0 q11EdgeS002G003082P00AtanH1_exact hBridge33
theorem q11EdgeS002G003082P00AtanP0_exact : (q11EdgeS002G003082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63707e8db2b0c2fa : q11EdgeS002G003082P00AtanP1 = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanP1_exact : (q11EdgeS002G003082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P00AtanP1 = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63707e8db2b0c2fa
  have hBridge2 : q11EdgeS002G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge10 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5615865242277647150641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00AtanP0 * (q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5615865242277647150641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5615865242277647150641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P00AtanP0 * (q11EdgeS002G003082P00AtanDown ^ 2)) = q11EdgeS002G003082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00AtanDown ^ 2) 0 q11EdgeS002G003082P00AtanP0 q11EdgeS002G003082P00AtanP1 q11EdgeS002G003082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4101b34c4dc1d634 : q11EdgeS002G003082P00AtanP2 = N3.frac (31537942419422176529727347780503066146710881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanP2_exact : (q11EdgeS002G003082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P00AtanP2 = N3.frac (31537942419422176529727347780503066146710881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4101b34c4dc1d634
  have hBridge2 : q11EdgeS002G003082P00AtanP1 = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63707e8db2b0c2fa
  have hBridge3 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge10 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5615865242277647150641 : Int) * (5615865242277647150641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31537942419422176529727347780503066146710881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00AtanP1 * (q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (31537942419422176529727347780503066146710881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31537942419422176529727347780503066146710881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31537942419422176529727347780503066146710881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P00AtanP1 * (q11EdgeS002G003082P00AtanDown ^ 2)) = q11EdgeS002G003082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00AtanDown ^ 2) 1 q11EdgeS002G003082P00AtanP1 q11EdgeS002G003082P00AtanP2 q11EdgeS002G003082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7f72f6a9a079ce1 : q11EdgeS002G003082P00AtanP3 = N3.frac (177112834646186806747116485188498317991611241040296425383680824721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanP3_exact : (q11EdgeS002G003082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P00AtanP3 = N3.frac (177112834646186806747116485188498317991611241040296425383680824721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7f72f6a9a079ce1
  have hBridge2 : q11EdgeS002G003082P00AtanP2 = N3.frac (31537942419422176529727347780503066146710881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4101b34c4dc1d634
  have hBridge3 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge10 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31537942419422176529727347780503066146710881 : Int) * (5615865242277647150641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (177112834646186806747116485188498317991611241040296425383680824721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00AtanP2 * (q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (177112834646186806747116485188498317991611241040296425383680824721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177112834646186806747116485188498317991611241040296425383680824721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (177112834646186806747116485188498317991611241040296425383680824721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P00AtanP2 * (q11EdgeS002G003082P00AtanDown ^ 2)) = q11EdgeS002G003082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00AtanDown ^ 2) 2 q11EdgeS002G003082P00AtanP2 q11EdgeS002G003082P00AtanP3 q11EdgeS002G003082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e29c736ffbbda7b3 : q11EdgeS002G003082P00AtanP4 = N3.frac (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanP4_exact : (q11EdgeS002G003082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P00AtanP4 = N3.frac (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e29c736ffbbda7b3
  have hBridge2 : q11EdgeS002G003082P00AtanP3 = N3.frac (177112834646186806747116485188498317991611241040296425383680824721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7f72f6a9a079ce1
  have hBridge3 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge10 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177112834646186806747116485188498317991611241040296425383680824721 : Int) * (5615865242277647150641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00AtanP3 * (q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P00AtanP3 * (q11EdgeS002G003082P00AtanDown ^ 2)) = q11EdgeS002G003082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00AtanDown ^ 2) 3 q11EdgeS002G003082P00AtanP3 q11EdgeS002G003082P00AtanP4 q11EdgeS002G003082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac046a3a9446dd4f : q11EdgeS002G003082P00AtanP5 = N3.frac (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanP5_exact : (q11EdgeS002G003082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P00AtanP5 = N3.frac (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac046a3a9446dd4f
  have hBridge2 : q11EdgeS002G003082P00AtanP4 = N3.frac (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e29c736ffbbda7b3
  have hBridge3 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge10 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (994641812050788729731566905164438928140058253910676623504483800742354893646374603796161 : Int) * (5615865242277647150641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00AtanP4 * (q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P00AtanP4 * (q11EdgeS002G003082P00AtanDown ^ 2)) = q11EdgeS002G003082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00AtanDown ^ 2) 4 q11EdgeS002G003082P00AtanP4 q11EdgeS002G003082P00AtanP5 q11EdgeS002G003082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9be9ed00b969857 : q11EdgeS002G003082P00AtanP6 = N3.frac (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanP6_exact : (q11EdgeS002G003082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P00AtanP6 = N3.frac (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9be9ed00b969857
  have hBridge2 : q11EdgeS002G003082P00AtanP5 = N3.frac (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac046a3a9446dd4f
  have hBridge3 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74939076871 : Int) * (74939076871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5615865242277647150641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P00AtanDown ^ 2) = (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanDown) := pow_two q11EdgeS002G003082P00AtanDown
  have hBridge10 : (q11EdgeS002G003082P00AtanDown ^ 2) = N3.frac (5615865242277647150641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5585774380812080631009141120497128262984649991949726750610803867585431299620938613555700316339671403624489201 : Int) * (5615865242277647150641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P00AtanP5 * (q11EdgeS002G003082P00AtanDown ^ 2)) = N3.frac (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P00AtanP5 * (q11EdgeS002G003082P00AtanDown ^ 2)) = q11EdgeS002G003082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P00AtanDown ^ 2) 5 q11EdgeS002G003082P00AtanP5 q11EdgeS002G003082P00AtanP6 q11EdgeS002G003082P00AtanP5_exact hBridge19
def q11EdgeS002G003082P00AtanSeries : QI := ⟨((10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Rat) / (45045 * 2 ^ 520)), ((10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G003082P00AtanShifted : QI := ⟨((10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Rat) / (45045 * 2 ^ 520)), ((10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G003082P00AtanPositive : QI := ⟨((4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G003082P00AtanValue : QI := ⟨((1652285465987 : Rat) / 1099511627776), ((1652285465989 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f06df9213371c6f7 : q11EdgeS002G003082P00AtanSeries.lo = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48746cad464e9431 : q11EdgeS002G003082P00AtanSeries.hi = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanSeries_exact : atser q11EdgeS002G003082P00AtanRatio = q11EdgeS002G003082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P00AtanRatio q11EdgeS002G003082P00AtanDown q11EdgeS002G003082P00AtanUp q11EdgeS002G003082P00AtanH0 q11EdgeS002G003082P00AtanP6 q11EdgeS002G003082P00AtanSeries
    q11EdgeS002G003082P00AtanDown_exact q11EdgeS002G003082P00AtanUp_exact q11EdgeS002G003082P00AtanH0_exact q11EdgeS002G003082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P00AtanDown = N3.frac (74939076871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P00AtanUp = N3.frac (9367384609) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G003082P00AtanH0 = N3.frac (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fbdff2f86c67c837
  have hBridge7 : q11EdgeS002G003082P00AtanP6 = N3.frac (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9be9ed00b969857
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74939076871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74939076871 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (74939076871 : Int) * (8933679611014177548980904942871611255665575095302818655017369001639639894912567274621820568881488735640655369221938575685493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (669481703110676829613922403224999539371951366335321078211319445454045499125611240816843579065378834849095670146941742382935411446532403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanH0) = N3.frac (669481703110676829613922403224999539371951366335321078211319445454045499125611240816843579065378834849095670146941742382935411446532403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74939076871 : Int) * (31368956196407509690341633253743189713442024772966848050738340930077819401305714596265938586936078511691133823826820108586724727841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2350760619765614142726189060653950742428368356463248948808857039266107344126504143901159901325367903950913149832906243508869131549793252865511 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanP6) = N3.frac (2350760619765614142726189060653950742428368356463248948808857039266107344126504143901159901325367903950913149832906243508869131549793252865511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2350760619765614142726189060653950742428368356463248948808857039266107344126504143901159901325367903950913149832906243508869131549793252865511 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2350760619765614142726189060653950742428368356463248948808857039266107344126504143901159901325367903950913149832906243508869131549793252865511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanP6) / (13 : Rat)) = N3.frac (2350760619765614142726189060653950742428368356463248948808857039266107344126504143901159901325367903950913149832906243508869131549793252865511) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((669481703110676829613922403224999539371951366335321078211319445454045499125611240816843579065378834849095670146941742382935411446532403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2350760619765614142726189060653950742428368356463248948808857039266107344126504143901159901325367903950913149832906243508869131549793252865511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanH0) - ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanP6) / (13 : Rat))) = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((669481703110676829613922403224999539371951366335321078211319445454045499125611240816843579065378834849095670146941742382935411446532403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2350760619765614142726189060653950742428368356463248948808857039266107344126504143901159901325367903950913149832906243508869131549793252865511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10521598316450954812524302964480584492081592541922527217722826631004975544482346538789689001477106202048798125298392997317789016024653339842784551772911825867679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanH0) + ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanP6) / (13 : Rat))) = N3.frac (10521598316450954812524302964480584492081592541922527217722826631004975544482346538789689001477106202048798125298392997317789016024653339842784551772911825867679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9367384609 : Int) * 1099511627776 - (74939076871 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082P00AtanUp - q11EdgeS002G003082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10521598316450954812524302964480584492081592541922527217722826631004975544482346538789689001477106202048798125298392997317789016024653339842784551772911825867679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanH0) + ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P00AtanUp - q11EdgeS002G003082P00AtanDown)) = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P00AtanSeries.lo = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06df9213371c6f7
  have hBridge52 : q11EdgeS002G003082P00AtanSeries.hi = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48746cad464e9431
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanH0) - ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanP6) / (13 : Rat))) = q11EdgeS002G003082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanH0) + ((q11EdgeS002G003082P00AtanDown * q11EdgeS002G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P00AtanUp - q11EdgeS002G003082P00AtanDown)) = q11EdgeS002G003082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f6884c81247cc302 : q11EdgeS002G003082P00AtanShifted.lo = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0725bbf08dae84a7 : q11EdgeS002G003082P00AtanShifted.hi = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanShifted_exact : atanS q11EdgeS002G003082P00AtanReduced = q11EdgeS002G003082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P00AtanReduced q11EdgeS002G003082P00AtanRatio q11EdgeS002G003082P00AtanIndex q11EdgeS002G003082P00AtanSeries q11EdgeS002G003082P00AtanShifted
    q11EdgeS002G003082P00AtanIndex_exact q11EdgeS002G003082P00AtanRatio_exact q11EdgeS002G003082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P00AtanSeries.lo = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06df9213371c6f7
  have hBridge5 : q11EdgeS002G003082P00AtanSeries.hi = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48746cad464e9431
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P00AtanSeries.lo) = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P00AtanSeries.hi) = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P00AtanShifted.lo = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6884c81247cc302
  have hBridge17 : q11EdgeS002G003082P00AtanShifted.hi = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0725bbf08dae84a7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P00AtanSeries.lo) = q11EdgeS002G003082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P00AtanSeries.hi) = q11EdgeS002G003082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a3910f0f20af5895 : q11EdgeS002G003082P00AtanPositive.lo = N3.frac (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b02f327e0be0e4af : q11EdgeS002G003082P00AtanPositive.hi = N3.frac (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P00AtanPositive_exact : atanP q11EdgeS002G003082P00AtanMagnitude = q11EdgeS002G003082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P00AtanMagnitude q11EdgeS002G003082P00AtanReduced q11EdgeS002G003082P00AtanShifted q11EdgeS002G003082P00AtanPositive
    q11EdgeS002G003082P00AtanReduced_exact q11EdgeS002G003082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P00AtanMagnitude = N3.frac (897814184476525525533) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (1 : Int) * 61192046075000000000 < (897814184476525525533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 836622138401525525532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P00AtanShifted.lo = N3.frac (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6884c81247cc302
  have hBridge24 : q11EdgeS002G003082P00AtanShifted.hi = N3.frac (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0725bbf08dae84a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10521598316591573975973286834543168539297625718164972821059170256495426269728671408764825343835425390461293121139287401430152777352978793907258092584533666845599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P00AtanShifted.hi) = N3.frac (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10521598316450938521753207988774575399591402210043882189130116340689760299103064424665794204803388967010681940498818617489660673984385823379702911705669467876449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P00AtanShifted.lo) = N3.frac (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P00AtanPositive.lo = N3.frac (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3910f0f20af5895
  have hBridge46 : q11EdgeS002G003082P00AtanPositive.hi = N3.frac (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b02f327e0be0e4af
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P00AtanShifted.hi) = q11EdgeS002G003082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P00AtanShifted.lo) = q11EdgeS002G003082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P00AtanValue_exact : atanI q11EdgeS002G003082P00AtanArgument = q11EdgeS002G003082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P00AtanArgument q11EdgeS002G003082P00AtanMagnitude q11EdgeS002G003082P00AtanPositive q11EdgeS002G003082P00AtanValue
    q11EdgeS002G003082P00AtanMagnitude_exact q11EdgeS002G003082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P00AtanArgument = N3.frac (897814184476525525533) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (0 : Int) * 61192046075000000000 ≤ (897814184476525525533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897814184476525525533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P00AtanPositive.lo = N3.frac (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3910f0f20af5895
  have hBridge10 : q11EdgeS002G003082P00AtanPositive.hi = N3.frac (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b02f327e0be0e4af
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1652285465987 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 501942100043547323125996066623975488434497468903386952745460902233778520707905483601617679512887396732799127672939602437138831193484035066980820044468598720112748749737951232 rfl
  have hInt13 : (4431591034050566984414292691894201507271475671860692318011822169365601268404676547853324710050928981862328401066512311207062765520974380928587615117606120488288677824603030557 : Int) * 1099511627776 < ((1652285465987 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2447055498610086887568886531248008587797475350376810116100036291284028416473065822892720346663519658444434686057579265535064995228704115534762850460800239679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P00AtanPositive.lo) = N3.frac (1652285465987) 1099511627776 := root129_rdn_cert (1652285465987 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1652285465989 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 502283758487666778059942355059908403531343485558823195809590504052183744163465595648185837941136745024750318551584683660405755715323218927534533864019453625878453218101428223 rfl
  have hInt17 : (4431591034053249392842354003087096470082652407011175335468044859920087618484042106485156129438220031163862346687515592514528755286812357549323939060791588962114008420781718499 : Int) * 1099511627776 ≤ (1652285465989 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2446713840165967432634940242812075672700629333721373873035906689465623193017505710846152188235270310152483495178934184311798070706864931674209136641249384774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G003082P00AtanPositive.hi) = N3.frac (1652285465989) 1099511627776 := root129_rup_cert (1652285465989 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P00AtanValue.lo = N3.frac (1652285465987) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G003082P00AtanValue.hi = N3.frac (1652285465989) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652285465987 : Int) * 1099511627776 = (1652285465987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P00AtanPositive.lo) = q11EdgeS002G003082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652285465989 : Int) * 1099511627776 = (1652285465989 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P00AtanPositive.hi) = q11EdgeS002G003082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P00 : EV := ⟨⟨((-310715241123 : Rat) / 1099511627776), ((-9709851285 : Rat) / 34359738368)⟩, ⟨((1684208757705 : Rat) / 2199023255552), ((1684208757707 : Rat) / 2199023255552)⟩, ⟨((1652285465987 : Rat) / 1099511627776), ((1652285465989 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G003082P00AtU_exact : edge q11EdgeS002G003082P00U q11EdgeS002G003082Y = q11EdgeS002G003082P00 := by
  refine q11Edge082_exact q11EdgeS002G003082P00U q11EdgeS002G003082Y q11EdgeS002G003082P00LogArgument q11EdgeS002G003082P00AtanArgument q11EdgeS002G003082P00LogValue q11EdgeS002G003082P00AtanValue q11EdgeS002G003082P00
    q11EdgeS002G003082P00LogArgument_exact q11EdgeS002G003082P00AtanArgument_exact q11EdgeS002G003082P00LogValue_exact q11EdgeS002G003082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P00U = N3.frac (2693442553429576576599) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (2693442553429576576599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693442553429576576599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P00LogValue.lo = N3.frac (1684208757705) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082P00LogValue.hi = N3.frac (1684208757707) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1684208757705 : Int) * (2199023255552 : Int) = (1684208757705 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.lo) = N3.frac (1684208757705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1684208757707 : Int) * (2199023255552 : Int) = (1684208757707 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.hi) = N3.frac (1684208757707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P00AtanValue.lo = N3.frac (1652285465987) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G003082P00AtanValue.hi = N3.frac (1652285465989) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1684208757705 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514814497847 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.lo) - (1 : Rat)) = N3.frac (-514814497847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2693442553429576576599 : Int) * (-514814497847 : Int) * (2760084348938792638086916341760000 : Int) = (-1386623275623588932959647516082353 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1386623275623588932959647516082353) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (1652285465987 : Int) * (4312631795216863497010806784 : Int) = (947875578409962650165859375 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.lo) = N3.frac (947875578409962650165859375) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1386623275623588932959647516082353 : Int) * 4312631795216863497010806784 + (947875578409962650165859375 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-779982905441212836853497516082353 : Int) * 2760084348938792638086916341760000 * 4312631795216863497010806784 := rfl
  have hBridge57 : ((q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.lo)) = N3.frac (-779982905441212836853497516082353) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1684208757707 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514814497845 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.hi) - (1 : Rat)) = N3.frac (-514814497845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2693442553429576576599 : Int) * (-514814497845 : Int) * (552016869787758527617383268352000 : Int) = (-277324655123640409570557672585831 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.hi) - (1 : Rat))) = N3.frac (-277324655123640409570557672585831) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (1652285465989 : Int) * (4312631795216863497010806784 : Int) = (947875578411110001029765625 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.hi) = N3.frac (947875578411110001029765625) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-277324655123640409570557672585831 : Int) * 4312631795216863497010806784 + (947875578411110001029765625 : Int) * 552016869787758527617383268352000) * (552016869787758527617383268352000 : Int) = (-155996581087018329438747672585831 : Int) * 552016869787758527617383268352000 * 4312631795216863497010806784 := rfl
  have hBridge77 : ((q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.hi)) = N3.frac (-155996581087018329438747672585831) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-310715241123 : Int) * 2760084348938792638086916341760000 ≤ (-779982905441212836853497516082353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1213609987217708615006788698243072 rfl
  have hInt80 : (-779982905441212836853497516082353 : Int) * 1099511627776 < ((-310715241123 : Int)+1) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1546474361721084023080127643516927 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.lo))) = N3.frac (-310715241123) 1099511627776 := root129_rdn_cert (-310715241123 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552016869787758527617383268352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-310715241120 : Int)-1) * 552016869787758527617383268352000 < (-155996581087018329438747672585831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484752099213505885284194418950143 rfl
  have hInt84 : (-155996581087018329438747672585831 : Int) * 1099511627776 ≤ (-310715241120 : Int) * 552016869787758527617383268352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67264770574252642333188849401856 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.hi))) = N3.frac (-310715241120) 1099511627776 := root129_rup_cert (-310715241120 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P00.g.lo = N3.frac (-310715241123) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-310715241123 : Int) * 1099511627776 = (-310715241123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.lo))) = q11EdgeS002G003082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P00.g.hi = N3.frac (-9709851285) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-310715241120 : Int) * 34359738368 = (-9709851285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P00AtanValue.hi))) = q11EdgeS002G003082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P00.l.lo = N3.frac (1684208757705) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1684208757705 : Int) * 2199023255552 = (1684208757705 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.lo) = q11EdgeS002G003082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P00.l.hi = N3.frac (1684208757707) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1684208757707 : Int) * 2199023255552 = (1684208757707 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P00LogValue.hi) = q11EdgeS002G003082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P00.a.lo = N3.frac (1652285465987) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1652285465987 : Int) * 1099511627776 = (1652285465987 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G003082P00AtanValue.lo = q11EdgeS002G003082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P00.a.hi = N3.frac (1652285465989) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1652285465989 : Int) * 1099511627776 = (1652285465989 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G003082P00AtanValue.hi = q11EdgeS002G003082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P00_exact : edge (q11EdgeS002G003082X - pinnedEdge 0) q11EdgeS002G003082Y = q11EdgeS002G003082P00 := by
  rw [q11EdgeS002G003082P00U_exact]
  exact q11EdgeS002G003082P00AtU_exact

end Li2Lean.P0.Q11Data
end
