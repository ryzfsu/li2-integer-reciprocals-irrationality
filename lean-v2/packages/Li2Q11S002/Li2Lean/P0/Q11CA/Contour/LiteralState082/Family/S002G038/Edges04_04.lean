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
def q11EdgeS002G038082P04U : Rat := ((2061153222494698382059 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082P04LogArgument : Rat := ((4316414476067553849618541177407792333079481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082P04AtanArgument : Rat := ((2061153222494698382059 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082P04U_exact : q11EdgeS002G038082X - pinnedEdge 4 = q11EdgeS002G038082P04U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (24 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (2061153222494698382059 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 4) = N3.frac (2061153222494698382059) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P04U = N3.frac (2061153222494698382059) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2061153222494698382059 : Int) * 1260383001005667205000 = (2061153222494698382059 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 4) = q11EdgeS002G038082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P04LogArgument_exact : q11EdgeS002G038082P04U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P04LogArgument := by
  have hBridge1 : q11EdgeS002G038082P04U = N3.frac (2061153222494698382059) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2061153222494698382059 : Int) * (2061153222494698382059 : Int) * (1588565309224051698690396527212512025000000 : Int) = (4248352606600279612442916177407792333079481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082P04U * q11EdgeS002G038082P04U) = N3.frac (4248352606600279612442916177407792333079481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04U ^ 2) = (q11EdgeS002G038082P04U * q11EdgeS002G038082P04U) := pow_two q11EdgeS002G038082P04U
  have hBridge8 : (q11EdgeS002G038082P04U ^ 2) = N3.frac (4248352606600279612442916177407792333079481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4248352606600279612442916177407792333079481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (4316414476067553849618541177407792333079481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P04U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (4316414476067553849618541177407792333079481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P04LogArgument = N3.frac (4316414476067553849618541177407792333079481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4316414476067553849618541177407792333079481 : Int) * 1588565309224051698690396527212512025000000 = (4316414476067553849618541177407792333079481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082P04U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P04AtanArgument_exact : q11EdgeS002G038082P04U / q11EdgeS002G038082Y = q11EdgeS002G038082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P04U = N3.frac (2061153222494698382059) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2061153222494698382059 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (2061153222494698382059 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P04U / q11EdgeS002G038082Y) = N3.frac (2061153222494698382059) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P04AtanArgument = N3.frac (2061153222494698382059) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2061153222494698382059 : Int) * 260886698525000000000 = (2061153222494698382059 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P04U / q11EdgeS002G038082Y) = q11EdgeS002G038082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P04LogK : Int := 2
def q11EdgeS002G038082P04LogDown : Rat := ((23340380031 : Rat) / 34359738368)
def q11EdgeS002G038082P04LogUp : Rat := ((746892160993 : Rat) / 1099511627776)
def q11EdgeS002G038082P04LogY : Rat := ((-11019358337 : Rat) / 57700118399)
theorem q11EdgeS002G038082P04LogK_exact : logRed q11EdgeS002G038082P04LogArgument = q11EdgeS002G038082P04LogK := by
  have hBridge1 : q11EdgeS002G038082P04LogArgument = N3.frac (4316414476067553849618541177407792333079481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-693544413468799740693545455186488238041079 : Int) * 4316414476067553849618541177407792333079481 + (1884483520261921089337583426814258256407642 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P04LogArgument.num = (4316414476067553849618541177407792333079481 : Int) ∧ q11EdgeS002G038082P04LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-693544413468799740693545455186488238041079) (1884483520261921089337583426814258256407642) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4316414476067553849618541177407792333079481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4316414476067553849618541177407792333079481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4316414476067553849618541177407792333079481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3177130618448103397380793054425024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4316414476067553849618541177407792333079481 : Int) * 1 * (3177130618448103397380793054425024050000000 : Int) = (4316414476067553849618541177407792333079481 : Int) * 1588565309224051698690396527212512025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P04LogArgument / pow2z (1 : Int)) = N3.frac (4316414476067553849618541177407792333079481) (3177130618448103397380793054425024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3177130618448103397380793054425024050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3177130618448103397380793054425024049999999 rfl
  have hInt41 : (4 : Int) * 3177130618448103397380793054425024050000000 < (4316414476067553849618541177407792333079481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240720954410247959332451314523280799238442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G038082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4316414476067553849618541177407792333079481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G038082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G038082P04LogDown_exact : rdn (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK) = q11EdgeS002G038082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogArgument = N3.frac (4316414476067553849618541177407792333079481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4316414476067553849618541177407792333079481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (4316414476067553849618541177407792333079481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK) = N3.frac (4316414476067553849618541177407792333079481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6354261236896206794761586108850048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746892160992 : Int) * 6354261236896206794761586108850048100000000 ≤ (4316414476067553849618541177407792333079481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3819592785422452373624382798649209895264256 rfl
  have hInt18 : (4316414476067553849618541177407792333079481 : Int) * 1099511627776 < ((746892160992 : Int)+1) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534668451473754421137203310200838204735743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK)) = N3.frac (746892160992) 1099511627776 := root129_rdn_cert (746892160992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P04LogDown = N3.frac (23340380031) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746892160992 : Int) * 34359738368 = (23340380031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK)) = q11EdgeS002G038082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P04LogUp_exact : rup (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK) = q11EdgeS002G038082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogArgument = N3.frac (4316414476067553849618541177407792333079481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4316414476067553849618541177407792333079481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (4316414476067553849618541177407792333079481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK) = N3.frac (4316414476067553849618541177407792333079481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6354261236896206794761586108850048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746892160993 : Int)-1) * 6354261236896206794761586108850048100000000 < (4316414476067553849618541177407792333079481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3819592785422452373624382798649209895264255 rfl
  have hInt18 : (4316414476067553849618541177407792333079481 : Int) * 1099511627776 ≤ (746892160993 : Int) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2534668451473754421137203310200838204735744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK)) = N3.frac (746892160993) 1099511627776 := root129_rup_cert (746892160993 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P04LogUp = N3.frac (746892160993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746892160993 : Int) * 1099511627776 = (746892160993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P04LogArgument / pow2z q11EdgeS002G038082P04LogK)) = q11EdgeS002G038082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P04LogY_exact : logCoordinate q11EdgeS002G038082P04LogDown = q11EdgeS002G038082P04LogY := by
  have hBridge1 : q11EdgeS002G038082P04LogDown = N3.frac (23340380031) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((23340380031 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-11019358337 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P04LogDown - (1 : Rat)) = N3.frac (-11019358337) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((23340380031 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57700118399 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P04LogDown + (1 : Rat)) = N3.frac (57700118399) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11019358337 : Int) * 34359738368 * (57700118399 : Int) = (-11019358337 : Int) * 34359738368 * (57700118399 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P04LogDown - (1 : Rat)) / (q11EdgeS002G038082P04LogDown + (1 : Rat))) = N3.frac (-11019358337) (57700118399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P04LogDown = ((q11EdgeS002G038082P04LogDown - (1 : Rat)) / (q11EdgeS002G038082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P04LogDown = N3.frac (-11019358337) (57700118399) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt23 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11019358337 : Int) * 57700118399 = (-11019358337 : Int) * 57700118399 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P04LogDown = q11EdgeS002G038082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P04LogH0 : Rat := ((204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044 : Rat) / 202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495)
def q11EdgeS002G038082P04LogH1 : Rat := ((20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421 : Rat) / 60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495)
def q11EdgeS002G038082P04LogH2 : Rat := ((3751341062484218350865915863938190902031765463944526061833007531424 : Rat) / 18266924124002842416526208413115096067385424011281889129108856352495)
def q11EdgeS002G038082P04LogH3 : Rat := ((161342759249340995369111029126374385989115865 : Rat) / 1097342025336538287626518882954508392593753699)
def q11EdgeS002G038082P04LogH4 : Rat := ((37715176619277704205332 : Rat) / 329601062662603213996899)
def q11EdgeS002G038082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P04LogP1 : Rat := ((121426258159211405569 : Rat) / 3329303663258618323201)
def q11EdgeS002G038082P04LogP2 : Rat := ((14744336170547454443676333267256604213761 : Rat) / 11084262882187255430570897807621296894886401)
def q11EdgeS002G038082P04LogP3 : Rat := ((1790349570231093690415796033996587338644028417808816941835009 : Rat) / 36902877018187560437426683662858779934111967699559371977997689601)
def q11EdgeS002G038082P04LogP4 : Rat := ((217395449110113973610948083098672615914335543554969955601749732696893900981765121 : Rat) / 122860883641434122761094925873142128098612671182901402959773981521640697613062694732801)
def q11EdgeS002G038082P04LogP5 : Rat := ((26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849 : Rat) / 409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001)
def q11EdgeS002G038082P04LogP6 : Rat := ((3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081 : Rat) / 1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201)
theorem q11EdgeS002G038082P04LogH6_exact : hsum (q11EdgeS002G038082P04LogY ^ 2) 6 0 = q11EdgeS002G038082P04LogH6 := by
  have hBridge1 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt2 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge6 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge8 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P04LogH5_exact : hsum (q11EdgeS002G038082P04LogY ^ 2) 5 1 = q11EdgeS002G038082P04LogH5 := by
  have hBridge1 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt2 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge6 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge8 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121426258159211405569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3329303663258618323201 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH6)) = q11EdgeS002G038082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 5 0 q11EdgeS002G038082P04LogH6 q11EdgeS002G038082P04LogH5 q11EdgeS002G038082P04LogH6_exact hBridge32
theorem q11EdgeS002G038082P04LogH4_exact : hsum (q11EdgeS002G038082P04LogY ^ 2) 4 2 = q11EdgeS002G038082P04LogH4 := by
  have hBridge1 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt2 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge6 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge8 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogH4 = N3.frac (37715176619277704205332) (329601062662603213996899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36622340295844801555211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121426258159211405569 : Int) * (1 : Int) * (36622340295844801555211 : Int) = (121426258159211405569 : Int) * 3329303663258618323201 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH5) = N3.frac (121426258159211405569) (36622340295844801555211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36622340295844801555211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329601062662603213996899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36622340295844801555211 + (121426258159211405569 : Int) * 9) * (329601062662603213996899 : Int) = (37715176619277704205332 : Int) * 9 * 36622340295844801555211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH5)) = N3.frac (37715176619277704205332) (329601062662603213996899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329601062662603213996899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329601062662603213996899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37715176619277704205332 : Int) * 329601062662603213996899 = (37715176619277704205332 : Int) * 329601062662603213996899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH5)) = q11EdgeS002G038082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 4 1 q11EdgeS002G038082P04LogH5 q11EdgeS002G038082P04LogH4 q11EdgeS002G038082P04LogH5_exact hBridge32
theorem q11EdgeS002G038082P04LogH3_exact : hsum (q11EdgeS002G038082P04LogY ^ 2) 3 3 = q11EdgeS002G038082P04LogH3 := by
  have hBridge1 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt2 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge6 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge8 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogH3 = N3.frac (161342759249340995369111029126374385989115865) (1097342025336538287626518882954508392593753699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P04LogH4 = N3.frac (37715176619277704205332) (329601062662603213996899) := rfl
  have hInt19 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329601062662603213996899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1097342025336538287626518882954508392593753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121426258159211405569 : Int) * (37715176619277704205332 : Int) * (1097342025336538287626518882954508392593753699 : Int) = (4579612772692668565322617275730329904293908 : Int) * 3329303663258618323201 * 329601062662603213996899 := rfl
  have hBridge23 : ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH4) = N3.frac (4579612772692668565322617275730329904293908) (1097342025336538287626518882954508392593753699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1097342025336538287626518882954508392593753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1097342025336538287626518882954508392593753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1097342025336538287626518882954508392593753699 + (4579612772692668565322617275730329904293908 : Int) * 7) * (1097342025336538287626518882954508392593753699 : Int) = (161342759249340995369111029126374385989115865 : Int) * 7 * 1097342025336538287626518882954508392593753699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH4)) = N3.frac (161342759249340995369111029126374385989115865) (1097342025336538287626518882954508392593753699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1097342025336538287626518882954508392593753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1097342025336538287626518882954508392593753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161342759249340995369111029126374385989115865 : Int) * 1097342025336538287626518882954508392593753699 = (161342759249340995369111029126374385989115865 : Int) * 1097342025336538287626518882954508392593753699 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH4)) = q11EdgeS002G038082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 3 2 q11EdgeS002G038082P04LogH4 q11EdgeS002G038082P04LogH3 q11EdgeS002G038082P04LogH4_exact hBridge32
theorem q11EdgeS002G038082P04LogH2_exact : hsum (q11EdgeS002G038082P04LogY ^ 2) 2 4 = q11EdgeS002G038082P04LogH2 := by
  have hBridge1 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt2 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge6 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge8 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogH2 = N3.frac (3751341062484218350865915863938190902031765463944526061833007531424) (18266924124002842416526208413115096067385424011281889129108856352495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P04LogH3 = N3.frac (161342759249340995369111029126374385989115865) (1097342025336538287626518882954508392593753699) := rfl
  have hInt19 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1097342025336538287626518882954508392593753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3653384824800568483305241682623019213477084802256377825821771270499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121426258159211405569 : Int) * (161342759249340995369111029126374385989115865 : Int) * (3653384824800568483305241682623019213477084802256377825821771270499 : Int) = (19591247536729973512134836263034337710936132337629647202247252185 : Int) * 3329303663258618323201 * 1097342025336538287626518882954508392593753699 := rfl
  have hBridge23 : ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH3) = N3.frac (19591247536729973512134836263034337710936132337629647202247252185) (3653384824800568483305241682623019213477084802256377825821771270499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3653384824800568483305241682623019213477084802256377825821771270499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18266924124002842416526208413115096067385424011281889129108856352495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3653384824800568483305241682623019213477084802256377825821771270499 + (19591247536729973512134836263034337710936132337629647202247252185 : Int) * 5) * (18266924124002842416526208413115096067385424011281889129108856352495 : Int) = (3751341062484218350865915863938190902031765463944526061833007531424 : Int) * 5 * 3653384824800568483305241682623019213477084802256377825821771270499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH3)) = N3.frac (3751341062484218350865915863938190902031765463944526061833007531424) (18266924124002842416526208413115096067385424011281889129108856352495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18266924124002842416526208413115096067385424011281889129108856352495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18266924124002842416526208413115096067385424011281889129108856352495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3751341062484218350865915863938190902031765463944526061833007531424 : Int) * 18266924124002842416526208413115096067385424011281889129108856352495 = (3751341062484218350865915863938190902031765463944526061833007531424 : Int) * 18266924124002842416526208413115096067385424011281889129108856352495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH3)) = q11EdgeS002G038082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 2 3 q11EdgeS002G038082P04LogH3 q11EdgeS002G038082P04LogH2 q11EdgeS002G038082P04LogH3_exact hBridge32
theorem q11EdgeS002G038082P04LogH1_exact : hsum (q11EdgeS002G038082P04LogY ^ 2) 1 5 = q11EdgeS002G038082P04LogH1 := by
  have hBridge1 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt2 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge6 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge8 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogH1 = N3.frac (20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421) (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P04LogH2 = N3.frac (3751341062484218350865915863938190902031765463944526061833007531424) (18266924124002842416526208413115096067385424011281889129108856352495) := rfl
  have hInt19 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18266924124002842416526208413115096067385424011281889129108856352495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121426258159211405569 : Int) * (3751341062484218350865915863938190902031765463944526061833007531424 : Int) * (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) = (455511308296459101727397481622517337475456210671943076673018110774619065028577976100256 : Int) * 3329303663258618323201 * 18266924124002842416526208413115096067385424011281889129108856352495 := rfl
  have hBridge23 : ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH2) = N3.frac (455511308296459101727397481622517337475456210671943076673018110774619065028577976100256) (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 + (455511308296459101727397481622517337475456210671943076673018110774619065028577976100256 : Int) * 3) * (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) = (20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421 : Int) * 3 * 60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH2)) = N3.frac (20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421) (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421 : Int) * 60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 = (20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421 : Int) * 60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH2)) = q11EdgeS002G038082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 1 4 q11EdgeS002G038082P04LogH2 q11EdgeS002G038082P04LogH1 q11EdgeS002G038082P04LogH2_exact hBridge32
theorem q11EdgeS002G038082P04LogH0_exact : hsum (q11EdgeS002G038082P04LogY ^ 2) 0 6 = q11EdgeS002G038082P04LogH0 := by
  have hBridge1 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt2 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge6 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge8 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P04LogH0 = N3.frac (204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044) (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P04LogH1 = N3.frac (20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421) (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495) := rfl
  have hInt19 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121426258159211405569 : Int) * (20727557109133089357308060250690968473746546955850674565035725061845334171183922607012421 : Int) * (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) = (2516869700543392165994340193144237350808462031429293035509309816152832992961830258209820816627980363251572549 : Int) * 3329303663258618323201 * 60816137402509890766741988307205353408813272235536194465088120853212145318466033892736495 := rfl
  have hBridge23 : ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH1) = N3.frac (2516869700543392165994340193144237350808462031429293035509309816152832992961830258209820816627980363251572549) (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 + (2516869700543392165994340193144237350808462031429293035509309816152832992961830258209820816627980363251572549 : Int) * 1) * (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) = (204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044 : Int) * 1 * 202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH1)) = N3.frac (204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044) (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044 : Int) * 202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 = (204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044 : Int) * 202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P04LogY ^ 2) * q11EdgeS002G038082P04LogH1)) = q11EdgeS002G038082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 0 5 q11EdgeS002G038082P04LogH1 q11EdgeS002G038082P04LogH0 q11EdgeS002G038082P04LogH1_exact hBridge32
theorem q11EdgeS002G038082P04LogP0_exact : (q11EdgeS002G038082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P04LogP0 := by
  have hBridge1 : q11EdgeS002G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P04LogP1_exact : (q11EdgeS002G038082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P04LogP1 := by
  have hBridge1 : q11EdgeS002G038082P04LogP1 = N3.frac (121426258159211405569) (3329303663258618323201) := rfl
  have hBridge2 : q11EdgeS002G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt4 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge8 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge10 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121426258159211405569 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 1 * 3329303663258618323201 := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogP0 * (q11EdgeS002G038082P04LogY ^ 2)) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121426258159211405569 : Int) * 3329303663258618323201 = (121426258159211405569 : Int) * 3329303663258618323201 := rfl
  have hBridge19 : (q11EdgeS002G038082P04LogP0 * (q11EdgeS002G038082P04LogY ^ 2)) = q11EdgeS002G038082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 0 q11EdgeS002G038082P04LogP0 q11EdgeS002G038082P04LogP1 q11EdgeS002G038082P04LogP0_exact hBridge19
theorem q11EdgeS002G038082P04LogP2_exact : (q11EdgeS002G038082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P04LogP2 := by
  have hBridge1 : q11EdgeS002G038082P04LogP2 = N3.frac (14744336170547454443676333267256604213761) (11084262882187255430570897807621296894886401) := rfl
  have hBridge2 : q11EdgeS002G038082P04LogP1 = N3.frac (121426258159211405569) (3329303663258618323201) := rfl
  have hBridge3 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt4 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge8 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge10 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge9.trans hBridge8
  have hInt11 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11084262882187255430570897807621296894886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121426258159211405569 : Int) * (121426258159211405569 : Int) * (11084262882187255430570897807621296894886401 : Int) = (14744336170547454443676333267256604213761 : Int) * 3329303663258618323201 * 3329303663258618323201 := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogP1 * (q11EdgeS002G038082P04LogY ^ 2)) = N3.frac (14744336170547454443676333267256604213761) (11084262882187255430570897807621296894886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11084262882187255430570897807621296894886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11084262882187255430570897807621296894886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14744336170547454443676333267256604213761 : Int) * 11084262882187255430570897807621296894886401 = (14744336170547454443676333267256604213761 : Int) * 11084262882187255430570897807621296894886401 := rfl
  have hBridge19 : (q11EdgeS002G038082P04LogP1 * (q11EdgeS002G038082P04LogY ^ 2)) = q11EdgeS002G038082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 1 q11EdgeS002G038082P04LogP1 q11EdgeS002G038082P04LogP2 q11EdgeS002G038082P04LogP1_exact hBridge19
theorem q11EdgeS002G038082P04LogP3_exact : (q11EdgeS002G038082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P04LogP3 := by
  have hBridge1 : q11EdgeS002G038082P04LogP3 = N3.frac (1790349570231093690415796033996587338644028417808816941835009) (36902877018187560437426683662858779934111967699559371977997689601) := rfl
  have hBridge2 : q11EdgeS002G038082P04LogP2 = N3.frac (14744336170547454443676333267256604213761) (11084262882187255430570897807621296894886401) := rfl
  have hBridge3 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt4 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge8 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge10 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge9.trans hBridge8
  have hInt11 : (11084262882187255430570897807621296894886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36902877018187560437426683662858779934111967699559371977997689601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14744336170547454443676333267256604213761 : Int) * (121426258159211405569 : Int) * (36902877018187560437426683662858779934111967699559371977997689601 : Int) = (1790349570231093690415796033996587338644028417808816941835009 : Int) * 11084262882187255430570897807621296894886401 * 3329303663258618323201 := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogP2 * (q11EdgeS002G038082P04LogY ^ 2)) = N3.frac (1790349570231093690415796033996587338644028417808816941835009) (36902877018187560437426683662858779934111967699559371977997689601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36902877018187560437426683662858779934111967699559371977997689601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36902877018187560437426683662858779934111967699559371977997689601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1790349570231093690415796033996587338644028417808816941835009 : Int) * 36902877018187560437426683662858779934111967699559371977997689601 = (1790349570231093690415796033996587338644028417808816941835009 : Int) * 36902877018187560437426683662858779934111967699559371977997689601 := rfl
  have hBridge19 : (q11EdgeS002G038082P04LogP2 * (q11EdgeS002G038082P04LogY ^ 2)) = q11EdgeS002G038082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 2 q11EdgeS002G038082P04LogP2 q11EdgeS002G038082P04LogP3 q11EdgeS002G038082P04LogP2_exact hBridge19
theorem q11EdgeS002G038082P04LogP4_exact : (q11EdgeS002G038082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P04LogP4 := by
  have hBridge1 : q11EdgeS002G038082P04LogP4 = N3.frac (217395449110113973610948083098672615914335543554969955601749732696893900981765121) (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801) := rfl
  have hBridge2 : q11EdgeS002G038082P04LogP3 = N3.frac (1790349570231093690415796033996587338644028417808816941835009) (36902877018187560437426683662858779934111967699559371977997689601) := rfl
  have hBridge3 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt4 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge8 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge10 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge9.trans hBridge8
  have hInt11 : (36902877018187560437426683662858779934111967699559371977997689601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1790349570231093690415796033996587338644028417808816941835009 : Int) * (121426258159211405569 : Int) * (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 : Int) = (217395449110113973610948083098672615914335543554969955601749732696893900981765121 : Int) * 36902877018187560437426683662858779934111967699559371977997689601 * 3329303663258618323201 := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogP3 * (q11EdgeS002G038082P04LogY ^ 2)) = N3.frac (217395449110113973610948083098672615914335543554969955601749732696893900981765121) (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217395449110113973610948083098672615914335543554969955601749732696893900981765121 : Int) * 122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 = (217395449110113973610948083098672615914335543554969955601749732696893900981765121 : Int) * 122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 := rfl
  have hBridge19 : (q11EdgeS002G038082P04LogP3 * (q11EdgeS002G038082P04LogY ^ 2)) = q11EdgeS002G038082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 3 q11EdgeS002G038082P04LogP3 q11EdgeS002G038082P04LogP4 q11EdgeS002G038082P04LogP3_exact hBridge19
theorem q11EdgeS002G038082P04LogP5_exact : (q11EdgeS002G038082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P04LogP5 := by
  have hBridge1 : q11EdgeS002G038082P04LogP5 = N3.frac (26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849) (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001) := rfl
  have hBridge2 : q11EdgeS002G038082P04LogP4 = N3.frac (217395449110113973610948083098672615914335543554969955601749732696893900981765121) (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801) := rfl
  have hBridge3 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt4 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge8 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge10 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge9.trans hBridge8
  have hInt11 : (122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217395449110113973610948083098672615914335543554969955601749732696893900981765121 : Int) * (121426258159211405569 : Int) * (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 : Int) = (26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849 : Int) * 122860883641434122761094925873142128098612671182901402959773981521640697613062694732801 * 3329303663258618323201 := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogP4 * (q11EdgeS002G038082P04LogY ^ 2)) = N3.frac (26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849) (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849 : Int) * 409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 = (26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849 : Int) * 409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 := rfl
  have hBridge19 : (q11EdgeS002G038082P04LogP4 * (q11EdgeS002G038082P04LogY ^ 2)) = q11EdgeS002G038082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 4 q11EdgeS002G038082P04LogP4 q11EdgeS002G038082P04LogP5 q11EdgeS002G038082P04LogP4_exact hBridge19
theorem q11EdgeS002G038082P04LogP6_exact : (q11EdgeS002G038082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P04LogP6 := by
  have hBridge1 : q11EdgeS002G038082P04LogP6 = N3.frac (3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081) (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201) := rfl
  have hBridge2 : q11EdgeS002G038082P04LogP5 = N3.frac (26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849) (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001) := rfl
  have hBridge3 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hInt4 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge8 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge10 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge9.trans hBridge8
  have hInt11 : (409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26397515926282404786213429555331679194374893708167458997228993940804174757680779893717551953029358849 : Int) * (121426258159211405569 : Int) * (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 : Int) = (3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081 : Int) * 409041189978617479196045874355544318446427799397464139237508092347659853888119261933655332775946529354016001 * 3329303663258618323201 := rfl
  have hBridge15 : (q11EdgeS002G038082P04LogP5 * (q11EdgeS002G038082P04LogY ^ 2)) = N3.frac (3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081) (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081 : Int) * 1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 = (3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081 : Int) * 1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 := rfl
  have hBridge19 : (q11EdgeS002G038082P04LogP5 * (q11EdgeS002G038082P04LogY ^ 2)) = q11EdgeS002G038082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04LogY ^ 2) 5 q11EdgeS002G038082P04LogP5 q11EdgeS002G038082P04LogP6 q11EdgeS002G038082P04LogP5_exact hBridge19
def q11EdgeS002G038082P04LogPositive : QI := ⟨((549532495777 : Rat) / 549755813888), ((1099064993609 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P04LogPositive_exact : logPos q11EdgeS002G038082P04LogArgument q11EdgeS002G038082P04LogK = q11EdgeS002G038082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P04LogArgument q11EdgeS002G038082P04LogK q11EdgeS002G038082P04LogDown q11EdgeS002G038082P04LogUp q11EdgeS002G038082P04LogY q11EdgeS002G038082P04LogH0 q11EdgeS002G038082P04LogP6 q11EdgeS002G038082P04LogPositive
    q11EdgeS002G038082P04LogDown_exact q11EdgeS002G038082P04LogUp_exact q11EdgeS002G038082P04LogY_exact q11EdgeS002G038082P04LogH0_exact q11EdgeS002G038082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P04LogDown = N3.frac (23340380031) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G038082P04LogUp = N3.frac (746892160993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P04LogY = N3.frac (-11019358337) (57700118399) := rfl
  have hBridge7 : q11EdgeS002G038082P04LogH0 = N3.frac (204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044) (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495) := rfl
  have hBridge8 : q11EdgeS002G038082P04LogP6 = N3.frac (3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081) (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (23340380031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23340380030 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57700118399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57700118398 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11019358337 : Int) * 1 < (0 : Int) * 57700118399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11019358336 rfl
  have hBridge16 : q11EdgeS002G038082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082P04LogY) = N3.frac (11019358337) (57700118399) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11019358337) (57700118399))
  have hInt18 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11019358337 : Int) * (204992258739959044368037047999138674981790222733174041958075815528244460667580864915369210540721512393489493044 : Int) * (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 : Int) = (-2258883155366628810595481941194177926979723414059888305722710542319234656631375789426844509605007875588447269696304907828 : Int) * 57700118399 * 202475389039415652202042707805994437630981760701744748922566505712091627674619034657159389724093532030237920495 := rfl
  have hBridge22 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0) = N3.frac (-2258883155366628810595481941194177926979723414059888305722710542319234656631375789426844509605007875588447269696304907828) (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2258883155366628810595481941194177926979723414059888305722710542319234656631375789426844509605007875588447269696304907828 : Int) * (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 : Int) = (-4517766310733257621190963882388355853959446828119776611445421084638469313262751578853689019210015751176894539392609815656 : Int) * 1 * 11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) = N3.frac (-4517766310733257621190963882388355853959446828119776611445421084638469313262751578853689019210015751176894539392609815656) (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78577309807466055256609022261607271218437438364515750318960798566920170159816383539660398482310777250937660256922190664447795647918797859199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11019358337 : Int) * (3205351583626661878584671395096982826157721294659938969004264745512527853078450906369226988071832688300842331872178030081 : Int) * (78577309807466055256609022261607271218437438364515750318960798566920170159816383539660398482310777250937660256922190664447795647918797859199 : Int) = (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297 : Int) * 57700118399 * 1361822332219475611835633562121822349337835339933264082503062292666339354556380301885425226167234389541649443937082806893943539201 := rfl
  have hBridge32 : ((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) = N3.frac (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297) (78577309807466055256609022261607271218437438364515750318960798566920170159816383539660398482310777250937660256922190664447795647918797859199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57700118399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11019358337 : Int) * (-11019358337 : Int) * (3329303663258618323201 : Int) = (121426258159211405569 : Int) * 57700118399 * 57700118399 := rfl
  have hBridge37 : (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) = N3.frac (121426258159211405569) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082P04LogY ^ 2) = (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogY) := pow_two q11EdgeS002G038082P04LogY
  have hBridge39 : (q11EdgeS002G038082P04LogY ^ 2) = N3.frac (121426258159211405569) (3329303663258618323201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3329303663258618323201 - (121426258159211405569 : Int) * 1) * (3329303663258618323201 : Int) = (3207877405099406917632 : Int) * 1 * 3329303663258618323201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2)) = N3.frac (3207877405099406917632) (3329303663258618323201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (78577309807466055256609022261607271218437438364515750318960798566920170159816383539660398482310777250937660256922190664447795647918797859199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3329303663258618323201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (75711440643462272639078350700946113698064501055007184986860638053127354125354297314718073779952517100701119440955737203424657796322891399168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3207877405099406917632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297 : Int) * 3329303663258618323201 * (75711440643462272639078350700946113698064501055007184986860638053127354125354297314718073779952517100701119440955737203424657796322891399168 : Int) = (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297 : Int) * 78577309807466055256609022261607271218437438364515750318960798566920170159816383539660398482310777250937660256922190664447795647918797859199 * (3207877405099406917632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))) = N3.frac (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297) (75711440643462272639078350700946113698064501055007184986860638053127354125354297314718073779952517100701119440955737203424657796322891399168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (75711440643462272639078350700946113698064501055007184986860638053127354125354297314718073779952517100701119440955737203424657796322891399168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297 : Int) * (37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 : Int) = (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297 : Int) * 1 * 75711440643462272639078350700946113698064501055007184986860638053127354125354297314718073779952517100701119440955737203424657796322891399168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2)))) = N3.frac (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297) (37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G038082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G038082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G038082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((746892160993 : Int) * 34359738368 - (23340380031 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS002G038082P04LogUp - q11EdgeS002G038082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746892160992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23340380031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (746892160992 : Int) = (1 : Int) * 1099511627776 * (23340380031 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082P04LogUp - q11EdgeS002G038082P04LogDown) / q11EdgeS002G038082P04LogDown) = N3.frac (1) (746892160992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4517766310733257621190963882388355853959446828119776611445421084638469313262751578853689019210015751176894539392609815656 : Int) * 37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 - (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297 : Int) * 11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505) * (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 : Int) = (-805135583593790658204795047830383904244607807484002251355306373366376631384673922325665915335372523797145369460118824159048507339695654999479 : Int) * 11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 * 37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) = N3.frac (-805135583593790658204795047830383904244607807484002251355306373366376631384673922325665915335372523797145369460118824159048507339695654999479) (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-805135583593790658204795047830383904244607807484002251355306373366376631384673922325665915335372523797145369460118824159048507339695654999479 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120) * (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 : Int) = (198480496921951604780915214079406454252719611012367075512931027089306809396602506045216442673509819595607027654388013454609223843675566706935062261323619833 : Int) * 2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) + ((q11EdgeS002G038082P04LogK : Rat) * L2.lo)) = N3.frac (198480496921951604780915214079406454252719611012367075512931027089306809396602506045216442673509819595607027654388013454609223843675566706935062261323619833) (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (694021539231737499191551548092006042232257926337565862379555848820334079482414392051582342982898073423093594875427591031392696466293171159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4517766310733257621190963882388355853959446828119776611445421084638469313262751578853689019210015751176894539392609815656 : Int) * 37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 + (35320917696052609267262080497967358628966907825233432058008329312018657135764739110144947811254749088697009313838205794121304135297 : Int) * 11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505) * (694021539231737499191551548092006042232257926337565862379555848820334079482414392051582342982898073423093594875427591031392696466293171159040 : Int) = (-268378526569496570546336009477185016489399452765880796859876282328486802354207212463848204406476088186374323234482599878948623328784066705603 : Int) * 11682853920457870009831669310060440573243068663100157338708615062539396722762143346937181160094780741094826860701048687505 * 37855720321731136319539175350473056849032250527503592493430319026563677062677148657359036889976258550350559720477868601712328898161445699584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) = N3.frac (-268378526569496570546336009477185016489399452765880796859876282328486802354207212463848204406476088186374323234482599878948623328784066705603) (694021539231737499191551548092006042232257926337565862379555848820334079482414392051582342982898073423093594875427591031392696466293171159040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (694021539231737499191551548092006042232257926337565862379555848820334079482414392051582342982898073423093594875427591031392696466293171159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746892160992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-268378526569496570546336009477185016489399452765880796859876282328486802354207212463848204406476088186374323234482599878948623328784066705603 : Int) * 746892160992 + (1 : Int) * 694021539231737499191551548092006042232257926337565862379555848820334079482414392051582342982898073423093594875427591031392696466293171159040) * (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 : Int) = (-805135579705702074110546254151663592904209665184007364325923423777559968364451653856220558527097199289732168395487081603429572667144550181449 : Int) * 694021539231737499191551548092006042232257926337565862379555848820334079482414392051582342982898073423093594875427591031392696466293171159040 * 746892160992 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) + ((q11EdgeS002G038082P04LogUp - q11EdgeS002G038082P04LogDown) / q11EdgeS002G038082P04LogDown)) = N3.frac (-805135579705702074110546254151663592904209665184007364325923423777559968364451653856220558527097199289732168395487081603429572667144550181449) (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-805135579705702074110546254151663592904209665184007364325923423777559968364451653856220558527097199289732168395487081603429572667144550181449 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120) * (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 : Int) = (198480497292748627037615054902972007568411315913923750783276380897408659734060125098329174729666913679366592542629698463245459676061933585846877540215923207 : Int) * 2082064617695212497574654644276018126696773779012697587138667546461002238447243176154747028948694220269280784626282773094178089398879513477120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) + ((q11EdgeS002G038082P04LogUp - q11EdgeS002G038082P04LogDown) / q11EdgeS002G038082P04LogDown)) + ((q11EdgeS002G038082P04LogK : Rat) * L2.hi)) = N3.frac (198480497292748627037615054902972007568411315913923750783276380897408659734060125098329174729666913679366592542629698463245459676061933585846877540215923207) (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1099064991554 : Int) * 198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 ≤ (198480496921951604780915214079406454252719611012367075512931027089306809396602506045216442673509819595607027654388013454609223843675566706935062261323619833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156410114267056735027247576293051835875066196889578799492510713341494971128969958671301840662141159126559622151553301358107629179059406875840730898427281408 rfl
  have hInt115 : (198480496921951604780915214079406454252719611012367075512931027089306809396602506045216442673509819595607027654388013454609223843675566706935062261323619833 : Int) * 1099511627776 < ((1099064991554 : Int)+1) * 198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42151040832355467576536474102533999266761746818144587952812043088272850988572611076122001667713254885327049355927584442652457776857905124159269101572718591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) + ((q11EdgeS002G038082P04LogK : Rat) * L2.lo))) = N3.frac (1099064991554) 1099511627776 := root129_rdn_cert (1099064991554 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1099064993609 : Int)-1) * 198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 < (198480497292748627037615054902972007568411315913923750783276380897408659734060125098329174729666913679366592542629698463245459676061933585846877540215923207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7435056032135492613466010138046914251687684041805814024274807933949972197823520158551654345633254791446952128498144521441567307963263729744627843184197631 rfl
  have hInt119 : (198480497292748627037615054902972007568411315913923750783276380897408659734060125098329174729666913679366592542629698463245459676061933585846877540215923207 : Int) * 1099511627776 ≤ (1099064993609 : Int) * 198561155099412202603784050395585835141827943707723387445322756429767822117542569747423842329854414011886671507480885800760086955917312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191126099067276709990318040257538920890140259665917573421047948495817849919719049588872187984221159220439719378982741279318519647954048270255372156815802368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) + ((q11EdgeS002G038082P04LogUp - q11EdgeS002G038082P04LogDown) / q11EdgeS002G038082P04LogDown)) + ((q11EdgeS002G038082P04LogK : Rat) * L2.hi))) = N3.frac (1099064993609) 1099511627776 := root129_rup_cert (1099064993609 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082P04LogPositive.lo = N3.frac (549532495777) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G038082P04LogPositive.hi = N3.frac (1099064993609) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1099064991554 : Int) * 549755813888 = (549532495777 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) + ((q11EdgeS002G038082P04LogK : Rat) * L2.lo))) = q11EdgeS002G038082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1099064993609 : Int) * 1099511627776 = (1099064993609 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082P04LogY * q11EdgeS002G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P04LogY) * q11EdgeS002G038082P04LogP6) / ((1 : Rat) - (q11EdgeS002G038082P04LogY ^ 2))))) + ((q11EdgeS002G038082P04LogUp - q11EdgeS002G038082P04LogDown) / q11EdgeS002G038082P04LogDown)) + ((q11EdgeS002G038082P04LogK : Rat) * L2.hi))) = q11EdgeS002G038082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082P04LogValue : QI := ⟨((549532495777 : Rat) / 549755813888), ((1099064993609 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P04LogValue_exact : logI q11EdgeS002G038082P04LogArgument = q11EdgeS002G038082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P04LogArgument q11EdgeS002G038082P04LogK q11EdgeS002G038082P04LogPositive q11EdgeS002G038082P04LogValue q11EdgeS002G038082P04LogK_exact q11EdgeS002G038082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P04LogArgument = N3.frac (4316414476067553849618541177407792333079481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (4316414476067553849618541177407792333079481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4316414476067553849618541177407792333079480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P04LogPositive.lo = N3.frac (549532495777) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G038082P04LogPositive.hi = N3.frac (1099064993609) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082P04LogValue.lo = N3.frac (549532495777) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G038082P04LogValue.hi = N3.frac (1099064993609) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549532495777 : Int) * 549755813888 = (549532495777 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G038082P04LogPositive.lo = q11EdgeS002G038082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1099064993609 : Int) * 1099511627776 = (1099064993609 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082P04LogPositive.hi = q11EdgeS002G038082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P04AtanMagnitude : Rat := ((2061153222494698382059 : Rat) / 260886698525000000000)
def q11EdgeS002G038082P04AtanReduced : Rat := ((260886698525000000000 : Rat) / 2061153222494698382059)
def q11EdgeS002G038082P04AtanRatio : Rat := ((-1017606428394698382059 : Rat) / 8505499588503793528236)
def q11EdgeS002G038082P04AtanDown : Rat := ((-131546664471 : Rat) / 1099511627776)
def q11EdgeS002G038082P04AtanUp : Rat := ((-65773332235 : Rat) / 549755813888)
def q11EdgeS002G038082P04AtanIndex : Nat := 1
theorem q11EdgeS002G038082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P04AtanArgument = q11EdgeS002G038082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P04AtanArgument = N3.frac (2061153222494698382059) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (2061153222494698382059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2061153222494698382059 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P04AtanMagnitude = N3.frac (2061153222494698382059) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2061153222494698382059 : Int) * 260886698525000000000 = (2061153222494698382059 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082P04AtanArgument = q11EdgeS002G038082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P04AtanMagnitude = q11EdgeS002G038082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P04AtanMagnitude = N3.frac (2061153222494698382059) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (2061153222494698382059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1800266523969698382058 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (2061153222494698382059 : Int) = (260886698525000000000 : Int) * 1 * (2061153222494698382059 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P04AtanMagnitude) = N3.frac (260886698525000000000) (2061153222494698382059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P04AtanReduced = N3.frac (260886698525000000000) (2061153222494698382059) := rfl
  have hInt14 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 2061153222494698382059 = (260886698525000000000 : Int) * 2061153222494698382059 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P04AtanMagnitude) = q11EdgeS002G038082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P04AtanIndex_exact : atIdx q11EdgeS002G038082P04AtanReduced = q11EdgeS002G038082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P04AtanReduced = N3.frac (260886698525000000000) (2061153222494698382059) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2061153222494698382059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2061153222494698382058 rfl
  have hInt12 : (1 : Int) * 2061153222494698382059 ≤ (260886698525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25940365705301617941 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G038082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2061153222494698382059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2061153222494698382058 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (260886698525000000000 : Int) * 8 < (3 : Int) * 2061153222494698382059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4096366079284095146176 rfl
  have hBridge25 : q11EdgeS002G038082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G038082P04AtanIndex]
theorem q11EdgeS002G038082P04AtanRatio_exact : (q11EdgeS002G038082P04AtanReduced - (q11EdgeS002G038082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P04AtanReduced * ((q11EdgeS002G038082P04AtanIndex : Rat) / 4)) = q11EdgeS002G038082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P04AtanReduced = N3.frac (260886698525000000000) (2061153222494698382059) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G038082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G038082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8244612889978793528236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 4 - (1 : Int) * 2061153222494698382059) * (8244612889978793528236 : Int) = (-1017606428394698382059 : Int) * 2061153222494698382059 * 4 := rfl
  have hBridge16 : (q11EdgeS002G038082P04AtanReduced - ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1017606428394698382059) (8244612889978793528236) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (1 : Int) * (2061153222494698382059 : Int) = (65221674631250000000 : Int) * 2061153222494698382059 * 4 := rfl
  have hBridge22 : (q11EdgeS002G038082P04AtanReduced * ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (65221674631250000000) (2061153222494698382059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2061153222494698382059 + (65221674631250000000 : Int) * 1) * (2061153222494698382059 : Int) = (2126374897125948382059 : Int) * 1 * 2061153222494698382059 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P04AtanReduced * ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2126374897125948382059) (2061153222494698382059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8244612889978793528236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2061153222494698382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8505499588503793528236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2126374897125948382059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1017606428394698382059 : Int) * 2061153222494698382059 * (8505499588503793528236 : Int) = (-1017606428394698382059 : Int) * 8244612889978793528236 * (2126374897125948382059 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P04AtanReduced - ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P04AtanReduced * ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1017606428394698382059) (8505499588503793528236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P04AtanRatio = N3.frac (-1017606428394698382059) (8505499588503793528236) := rfl
  have hInt35 : (8505499588503793528236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8505499588503793528236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1017606428394698382059 : Int) * 8505499588503793528236 = (-1017606428394698382059 : Int) * 8505499588503793528236 := rfl
  have hBridge38 : ((q11EdgeS002G038082P04AtanReduced - ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P04AtanReduced * ((q11EdgeS002G038082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P04AtanDown_exact : rdn q11EdgeS002G038082P04AtanRatio = q11EdgeS002G038082P04AtanDown := by
  have hBridge1 : q11EdgeS002G038082P04AtanRatio = N3.frac (-1017606428394698382059) (8505499588503793528236) := rfl
  have hInt2 : 0 < (8505499588503793528236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-131546664471 : Int) * 8505499588503793528236 ≤ (-1017606428394698382059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7560691503277712032372 rfl
  have hInt4 : (-1017606428394698382059 : Int) * 1099511627776 < ((-131546664471 : Int)+1) * 8505499588503793528236 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944808085226081495863 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P04AtanRatio) = N3.frac (-131546664471) 1099511627776 := root129_rdn_cert (-131546664471 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131546664471 : Int) * 1099511627776 = (-131546664471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P04AtanRatio) = q11EdgeS002G038082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P04AtanUp_exact : rup q11EdgeS002G038082P04AtanRatio = q11EdgeS002G038082P04AtanUp := by
  have hBridge1 : q11EdgeS002G038082P04AtanRatio = N3.frac (-1017606428394698382059) (8505499588503793528236) := rfl
  have hInt2 : 0 < (8505499588503793528236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-131546664470 : Int)-1) * 8505499588503793528236 < (-1017606428394698382059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7560691503277712032371 rfl
  have hInt4 : (-1017606428394698382059 : Int) * 1099511627776 ≤ (-131546664470 : Int) * 8505499588503793528236 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944808085226081495864 rfl
  have hBridge5 : (rup q11EdgeS002G038082P04AtanRatio) = N3.frac (-131546664470) 1099511627776 := root129_rup_cert (-131546664470 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P04AtanUp = N3.frac (-65773332235) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131546664470 : Int) * 549755813888 = (-65773332235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P04AtanRatio) = q11EdgeS002G038082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P04AtanH0 : Rat := ((989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G038082P04AtanH1 : Rat := ((815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G038082P04AtanH2 : Rat := ((134671546019793337300123809297068129844459607019829811613804982360859814477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G038082P04AtanH3 : Rat := ((15899632881378582093707400994412457067850647444455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G038082P04AtanH4 : Rat := ((13142443291359908238379367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P04AtanP1 : Rat := ((17304524933445853709841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082P04AtanP2 : Rat := ((299446583172249227766027049461884982620245281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082P04AtanP3 : Rat := ((5181780864739354365573769848285343459678442757870173340407223510321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082P04AtanP4 : Rat := ((89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082P04AtanP5 : Rat := ((1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082P04AtanP6 : Rat := ((26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082P04AtanH6_exact : hsum (-q11EdgeS002G038082P04AtanDown ^ 2) 6 0 = q11EdgeS002G038082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge8 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (-17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P04AtanH5_exact : hsum (-q11EdgeS002G038082P04AtanDown ^ 2) 5 1 = q11EdgeS002G038082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge8 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (-17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17304524933445853709841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH6)) = q11EdgeS002G038082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P04AtanDown ^ 2) 5 0 q11EdgeS002G038082P04AtanH6 q11EdgeS002G038082P04AtanH5 q11EdgeS002G038082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_99513533345baa52 : q11EdgeS002G038082P04AtanH4 = N3.frac (13142443291359908238379367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanH4_exact : hsum (-q11EdgeS002G038082P04AtanDown ^ 2) 4 2 = q11EdgeS002G038082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge8 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (-17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P04AtanH4 = N3.frac (13142443291359908238379367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99513533345baa52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17304524933445853709841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17304524933445853709841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH5) = N3.frac (-17304524933445853709841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17304524933445853709841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13142443291359908238379367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH5)) = N3.frac (13142443291359908238379367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13142443291359908238379367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13142443291359908238379367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH5)) = q11EdgeS002G038082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P04AtanDown ^ 2) 4 1 q11EdgeS002G038082P04AtanH5 q11EdgeS002G038082P04AtanH4 q11EdgeS002G038082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0eace17a0f8d9b90 : q11EdgeS002G038082P04AtanH3 = N3.frac (15899632881378582093707400994412457067850647444455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanH3_exact : hsum (-q11EdgeS002G038082P04AtanDown ^ 2) 3 3 = q11EdgeS002G038082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge8 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (-17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P04AtanH3 = N3.frac (15899632881378582093707400994412457067850647444455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0eace17a0f8d9b90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P04AtanH4 = N3.frac (13142443291359908238379367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99513533345baa52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17304524933445853709841 : Int) * (13142443291359908238379367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25269304180192858076161737923808021194944361183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH4) = N3.frac (-25269304180192858076161737923808021194944361183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25269304180192858076161737923808021194944361183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15899632881378582093707400994412457067850647444455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH4)) = N3.frac (15899632881378582093707400994412457067850647444455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15899632881378582093707400994412457067850647444455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15899632881378582093707400994412457067850647444455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH4)) = q11EdgeS002G038082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P04AtanDown ^ 2) 3 2 q11EdgeS002G038082P04AtanH4 q11EdgeS002G038082P04AtanH3 q11EdgeS002G038082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4feddaad0d67500 : q11EdgeS002G038082P04AtanH2 = N3.frac (134671546019793337300123809297068129844459607019829811613804982360859814477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanH2_exact : hsum (-q11EdgeS002G038082P04AtanDown ^ 2) 2 4 = q11EdgeS002G038082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge8 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (-17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P04AtanH2 = N3.frac (134671546019793337300123809297068129844459607019829811613804982360859814477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4feddaad0d67500
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P04AtanH3 = N3.frac (15899632881378582093707400994412457067850647444455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0eace17a0f8d9b90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17304524933445853709841 : Int) * (15899632881378582093707400994412457067850647444455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-275135593628451215558019652027319174851330607918569632311739027734381655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH3) = N3.frac (-275135593628451215558019652027319174851330607918569632311739027734381655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-275135593628451215558019652027319174851330607918569632311739027734381655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134671546019793337300123809297068129844459607019829811613804982360859814477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH3)) = N3.frac (134671546019793337300123809297068129844459607019829811613804982360859814477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134671546019793337300123809297068129844459607019829811613804982360859814477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134671546019793337300123809297068129844459607019829811613804982360859814477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH3)) = q11EdgeS002G038082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P04AtanDown ^ 2) 2 3 q11EdgeS002G038082P04AtanH3 q11EdgeS002G038082P04AtanH2 q11EdgeS002G038082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_996eef2a103d054a : q11EdgeS002G038082P04AtanH1 = N3.frac (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanH1_exact : hsum (-q11EdgeS002G038082P04AtanDown ^ 2) 1 5 = q11EdgeS002G038082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge8 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (-17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P04AtanH1 = N3.frac (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_996eef2a103d054a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P04AtanH2 = N3.frac (134671546019793337300123809297068129844459607019829811613804982360859814477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4feddaad0d67500
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17304524933445853709841 : Int) * (134671546019793337300123809297068129844459607019829811613804982360859814477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2330427125925214525220219179019447099896843313721707006577445371823586961490479769920105449168157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH2) = N3.frac (-2330427125925214525220219179019447099896843313721707006577445371823586961490479769920105449168157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2330427125925214525220219179019447099896843313721707006577445371823586961490479769920105449168157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH2)) = N3.frac (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH2)) = q11EdgeS002G038082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P04AtanDown ^ 2) 1 4 q11EdgeS002G038082P04AtanH2 q11EdgeS002G038082P04AtanH1 q11EdgeS002G038082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bcea8d6a765e1f73 : q11EdgeS002G038082P04AtanH0 = N3.frac (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanH0_exact : hsum (-q11EdgeS002G038082P04AtanDown ^ 2) 0 6 = q11EdgeS002G038082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge8 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (-17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P04AtanH0 = N3.frac (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcea8d6a765e1f73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P04AtanH1 = N3.frac (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_996eef2a103d054a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17304524933445853709841 : Int) * (815363727451774738146422699338219222822350711166146195409878682896083833541075172449080087123077289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4703160650505528484702825861959135347170709629046247741019715589076981827306239604115738171342461459232696713021607633683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH1) = N3.frac (-4703160650505528484702825861959135347170709629046247741019715589076981827306239604115738171342461459232696713021607633683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4703160650505528484702825861959135347170709629046247741019715589076981827306239604115738171342461459232696713021607633683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH1)) = N3.frac (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P04AtanDown ^ 2)) * q11EdgeS002G038082P04AtanH1)) = q11EdgeS002G038082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P04AtanDown ^ 2) 0 5 q11EdgeS002G038082P04AtanH1 q11EdgeS002G038082P04AtanH0 q11EdgeS002G038082P04AtanH1_exact hBridge33
theorem q11EdgeS002G038082P04AtanP0_exact : (q11EdgeS002G038082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_158d44e5697af014 : q11EdgeS002G038082P04AtanP1 = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanP1_exact : (q11EdgeS002G038082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P04AtanP1 = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_158d44e5697af014
  have hBridge2 : q11EdgeS002G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge10 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17304524933445853709841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04AtanP0 * (q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17304524933445853709841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17304524933445853709841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P04AtanP0 * (q11EdgeS002G038082P04AtanDown ^ 2)) = q11EdgeS002G038082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04AtanDown ^ 2) 0 q11EdgeS002G038082P04AtanP0 q11EdgeS002G038082P04AtanP1 q11EdgeS002G038082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8e2b8e1afc072794 : q11EdgeS002G038082P04AtanP2 = N3.frac (299446583172249227766027049461884982620245281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanP2_exact : (q11EdgeS002G038082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P04AtanP2 = N3.frac (299446583172249227766027049461884982620245281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e2b8e1afc072794
  have hBridge2 : q11EdgeS002G038082P04AtanP1 = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_158d44e5697af014
  have hBridge3 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge10 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17304524933445853709841 : Int) * (17304524933445853709841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (299446583172249227766027049461884982620245281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04AtanP1 * (q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (299446583172249227766027049461884982620245281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299446583172249227766027049461884982620245281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (299446583172249227766027049461884982620245281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P04AtanP1 * (q11EdgeS002G038082P04AtanDown ^ 2)) = q11EdgeS002G038082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04AtanDown ^ 2) 1 q11EdgeS002G038082P04AtanP1 q11EdgeS002G038082P04AtanP2 q11EdgeS002G038082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0253b4ebbd59b758 : q11EdgeS002G038082P04AtanP3 = N3.frac (5181780864739354365573769848285343459678442757870173340407223510321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanP3_exact : (q11EdgeS002G038082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P04AtanP3 = N3.frac (5181780864739354365573769848285343459678442757870173340407223510321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0253b4ebbd59b758
  have hBridge2 : q11EdgeS002G038082P04AtanP2 = N3.frac (299446583172249227766027049461884982620245281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e2b8e1afc072794
  have hBridge3 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge10 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (299446583172249227766027049461884982620245281 : Int) * (17304524933445853709841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5181780864739354365573769848285343459678442757870173340407223510321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04AtanP2 * (q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (5181780864739354365573769848285343459678442757870173340407223510321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5181780864739354365573769848285343459678442757870173340407223510321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5181780864739354365573769848285343459678442757870173340407223510321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P04AtanP2 * (q11EdgeS002G038082P04AtanDown ^ 2)) = q11EdgeS002G038082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04AtanDown ^ 2) 2 q11EdgeS002G038082P04AtanP2 q11EdgeS002G038082P04AtanP3 q11EdgeS002G038082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_951256eb8f69d4b3 : q11EdgeS002G038082P04AtanP4 = N3.frac (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanP4_exact : (q11EdgeS002G038082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P04AtanP4 = N3.frac (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_951256eb8f69d4b3
  have hBridge2 : q11EdgeS002G038082P04AtanP3 = N3.frac (5181780864739354365573769848285343459678442757870173340407223510321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0253b4ebbd59b758
  have hBridge3 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge10 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5181780864739354365573769848285343459678442757870173340407223510321 : Int) * (17304524933445853709841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04AtanP3 * (q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P04AtanP3 * (q11EdgeS002G038082P04AtanDown ^ 2)) = q11EdgeS002G038082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04AtanDown ^ 2) 3 q11EdgeS002G038082P04AtanP3 q11EdgeS002G038082P04AtanP4 q11EdgeS002G038082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_336e105da445add6 : q11EdgeS002G038082P04AtanP5 = N3.frac (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanP5_exact : (q11EdgeS002G038082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P04AtanP5 = N3.frac (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_336e105da445add6
  have hBridge2 : q11EdgeS002G038082P04AtanP4 = N3.frac (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_951256eb8f69d4b3
  have hBridge3 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge10 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89668256173534774387520843359859557417892020980422196046638871691315823285244092602768961 : Int) * (17304524933445853709841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04AtanP4 * (q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P04AtanP4 * (q11EdgeS002G038082P04AtanDown ^ 2)) = q11EdgeS002G038082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04AtanDown ^ 2) 4 q11EdgeS002G038082P04AtanP4 q11EdgeS002G038082P04AtanP5 q11EdgeS002G038082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_23c06c96f8fe93bf : q11EdgeS002G038082P04AtanP6 = N3.frac (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanP6_exact : (q11EdgeS002G038082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P04AtanP6 = N3.frac (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23c06c96f8fe93bf
  have hBridge2 : q11EdgeS002G038082P04AtanP5 = N3.frac (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_336e105da445add6
  have hBridge3 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131546664471 : Int) * (-131546664471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17304524933445853709841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P04AtanDown ^ 2) = (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanDown) := pow_two q11EdgeS002G038082P04AtanDown
  have hBridge10 : (q11EdgeS002G038082P04AtanDown ^ 2) = N3.frac (17304524933445853709841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1551666574693542602801327868220974319302964012016982504659750628167216688419299925430087601503178899810855045201 : Int) * (17304524933445853709841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P04AtanP5 * (q11EdgeS002G038082P04AtanDown ^ 2)) = N3.frac (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P04AtanP5 * (q11EdgeS002G038082P04AtanDown ^ 2)) = q11EdgeS002G038082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P04AtanDown ^ 2) 5 q11EdgeS002G038082P04AtanP5 q11EdgeS002G038082P04AtanP6 q11EdgeS002G038082P04AtanP5_exact hBridge19
def q11EdgeS002G038082P04AtanSeries : QI := ⟨((-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631 : Rat) / (5005 * 2 ^ 520)), ((-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G038082P04AtanShifted : QI := ⟨((206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961 : Rat) / (477313995361328125 * 2 ^ 520)), ((206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G038082P04AtanPositive : QI := ⟨((2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G038082P04AtanValue : QI := ⟨((1588676286425 : Rat) / 1099511627776), ((1588676286427 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f50414f3f1b39d81 : q11EdgeS002G038082P04AtanSeries.lo = N3.frac (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05cf605a9a1ac49b : q11EdgeS002G038082P04AtanSeries.hi = N3.frac (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanSeries_exact : atser q11EdgeS002G038082P04AtanRatio = q11EdgeS002G038082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P04AtanRatio q11EdgeS002G038082P04AtanDown q11EdgeS002G038082P04AtanUp q11EdgeS002G038082P04AtanH0 q11EdgeS002G038082P04AtanP6 q11EdgeS002G038082P04AtanSeries
    q11EdgeS002G038082P04AtanDown_exact q11EdgeS002G038082P04AtanUp_exact q11EdgeS002G038082P04AtanH0_exact q11EdgeS002G038082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P04AtanDown = N3.frac (-131546664471) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P04AtanUp = N3.frac (-65773332235) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082P04AtanH0 = N3.frac (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcea8d6a765e1f73
  have hBridge7 : q11EdgeS002G038082P04AtanP6 = N3.frac (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23c06c96f8fe93bf
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-131546664471 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131546664470 rfl
  have hBridge11 : q11EdgeS002G038082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-131546664471 : Int) * (989463042412954278532826055359200436269766020610204804698784136679072352649177620328297722841510603643590024496486177316077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-130160562846751738702021547263743211172815729554887482122303041049379334981473956395408809413225548088292007022321937885887392433000267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanH0) = N3.frac (-130160562846751738702021547263743211172815729554887482122303041049379334981473956395408809413225548088292007022321937885887392433000267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G038082P04AtanDown) = N3.frac (131546664471) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-131546664471) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (131546664471 : Int) * (26850852930178931103036686838263343611058145295778401573294528381478955164967751629037063102482986765148260074364929071638157593523041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3532140141166415039804592972716529906342447364495328444530873839058598805833665277080202200765583746980891844571928832996498239275796277234576311 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G038082P04AtanDown) * q11EdgeS002G038082P04AtanP6) = N3.frac (3532140141166415039804592972716529906342447364495328444530873839058598805833665277080202200765583746980891844571928832996498239275796277234576311) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3532140141166415039804592972716529906342447364495328444530873839058598805833665277080202200765583746980891844571928832996498239275796277234576311 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3532140141166415039804592972716529906342447364495328444530873839058598805833665277080202200765583746980891844571928832996498239275796277234576311 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G038082P04AtanDown) * q11EdgeS002G038082P04AtanP6) / (13 : Rat)) = N3.frac (3532140141166415039804592972716529906342447364495328444530873839058598805833665277080202200765583746980891844571928832996498239275796277234576311) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-130160562846751738702021547263743211172815729554887482122303041049379334981473956395408809413225548088292007022321937885887392433000267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3532140141166415039804592972716529906342447364495328444530873839058598805833665277080202200765583746980891844571928832996498239275796277234576311 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanH0) - (((-q11EdgeS002G038082P04AtanDown) * q11EdgeS002G038082P04AtanP6) / (13 : Rat))) = N3.frac (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-130160562846751738702021547263743211172815729554887482122303041049379334981473956395408809413225548088292007022321937885887392433000267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3532140141166415039804592972716529906342447364495328444530873839058598805833665277080202200765583746980891844571928832996498239275796277234576311 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2045608046571780480829125957783375039360942655526074846920987724058405929115839843221571391706499314354375046979574337083051056850613987506368423361090797257161 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanH0) + (((-q11EdgeS002G038082P04AtanDown) * q11EdgeS002G038082P04AtanP6) / (13 : Rat))) = N3.frac (-2045608046571780480829125957783375039360942655526074846920987724058405929115839843221571391706499314354375046979574337083051056850613987506368423361090797257161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-65773332235 : Int) * 1099511627776 - (-131546664471 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G038082P04AtanUp - q11EdgeS002G038082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2045608046571780480829125957783375039360942655526074846920987724058405929115839843221571391706499314354375046979574337083051056850613987506368423361090797257161 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanH0) + (((-q11EdgeS002G038082P04AtanDown) * q11EdgeS002G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P04AtanUp - q11EdgeS002G038082P04AtanDown)) = N3.frac (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G038082P04AtanSeries.lo = N3.frac (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f50414f3f1b39d81
  have hBridge53 : q11EdgeS002G038082P04AtanSeries.hi = N3.frac (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05cf605a9a1ac49b
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanH0) - (((-q11EdgeS002G038082P04AtanDown) * q11EdgeS002G038082P04AtanP6) / (13 : Rat))) = q11EdgeS002G038082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G038082P04AtanDown * q11EdgeS002G038082P04AtanH0) + (((-q11EdgeS002G038082P04AtanDown) * q11EdgeS002G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P04AtanUp - q11EdgeS002G038082P04AtanDown)) = q11EdgeS002G038082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_41a7a0ab59533873 : q11EdgeS002G038082P04AtanShifted.lo = N3.frac (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d50059dcd1cb01f : q11EdgeS002G038082P04AtanShifted.hi = N3.frac (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanShifted_exact : atanS q11EdgeS002G038082P04AtanReduced = q11EdgeS002G038082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P04AtanReduced q11EdgeS002G038082P04AtanRatio q11EdgeS002G038082P04AtanIndex q11EdgeS002G038082P04AtanSeries q11EdgeS002G038082P04AtanShifted
    q11EdgeS002G038082P04AtanIndex_exact q11EdgeS002G038082P04AtanRatio_exact q11EdgeS002G038082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G038082P04AtanSeries.lo = N3.frac (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f50414f3f1b39d81
  have hBridge9 : q11EdgeS002G038082P04AtanSeries.hi = N3.frac (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05cf605a9a1ac49b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2045608046574500228737824097364024575949934383553958531391649126960694701971914964302063313969851070048964546464749623803371442052021291150610786494561421016631 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G038082P04AtanSeries.lo) = N3.frac (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2045608046556156129334794416665310145225827858165803113216949543448355848532914857668778464777797182308542269663919403292788416703022270388093585493132814926281 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G038082P04AtanSeries.hi) = N3.frac (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G038082P04AtanShifted.lo = N3.frac (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41a7a0ab59533873
  have hBridge21 : q11EdgeS002G038082P04AtanShifted.hi = N3.frac (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d50059dcd1cb01f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G038082P04AtanSeries.lo) = q11EdgeS002G038082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G038082P04AtanSeries.hi) = q11EdgeS002G038082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G038082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_901462491ebcf51f : q11EdgeS002G038082P04AtanPositive.lo = N3.frac (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef5b082d4080aa2b : q11EdgeS002G038082P04AtanPositive.hi = N3.frac (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P04AtanPositive_exact : atanP q11EdgeS002G038082P04AtanMagnitude = q11EdgeS002G038082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P04AtanMagnitude q11EdgeS002G038082P04AtanReduced q11EdgeS002G038082P04AtanShifted q11EdgeS002G038082P04AtanPositive
    q11EdgeS002G038082P04AtanReduced_exact q11EdgeS002G038082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P04AtanMagnitude = N3.frac (2061153222494698382059) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (2061153222494698382059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1800266523969698382058 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P04AtanShifted.lo = N3.frac (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41a7a0ab59533873
  have hBridge24 : q11EdgeS002G038082P04AtanShifted.hi = N3.frac (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d50059dcd1cb01f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (206271997391265557352867766714184050189728132356515273978579321805300597117124888060021381261358020292586310079432587175720214757940109826168178808495732300479551302682174087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P04AtanShifted.hi) = N3.frac (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (206271997389516127703763839770627442719445488190755444340371589872702855321297080037855272860540229662122167489640259241622505732794256549248528105888845637745335279084739961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P04AtanShifted.lo) = N3.frac (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P04AtanPositive.lo = N3.frac (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_901462491ebcf51f
  have hBridge46 : q11EdgeS002G038082P04AtanPositive.hi = N3.frac (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef5b082d4080aa2b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P04AtanShifted.hi) = q11EdgeS002G038082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P04AtanShifted.lo) = q11EdgeS002G038082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P04AtanValue_exact : atanI q11EdgeS002G038082P04AtanArgument = q11EdgeS002G038082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P04AtanArgument q11EdgeS002G038082P04AtanMagnitude q11EdgeS002G038082P04AtanPositive q11EdgeS002G038082P04AtanValue
    q11EdgeS002G038082P04AtanMagnitude_exact q11EdgeS002G038082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P04AtanArgument = N3.frac (2061153222494698382059) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (2061153222494698382059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2061153222494698382059 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P04AtanPositive.lo = N3.frac (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_901462491ebcf51f
  have hBridge10 : q11EdgeS002G038082P04AtanPositive.hi = N3.frac (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef5b082d4080aa2b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1588676286425 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130723426155464866201675220523969900311415919995358674745179928747276663719493034256367144703371255484279885290567012739598001959855959944089819150057246230328577462766665728 rfl
  have hInt13 : (2367213889104345212644128747493082445024653291413698788008952047824990197792286406674268168483073907650377781698106645536527475848696789663510018078017039271018773112000716153 : Int) * 1099511627776 < ((1588676286425 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1507608573096554139739926222738243475373013424049195252391207400984838301381046580462709536505743775169738900115276802800515234941359679279101108908425441769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P04AtanPositive.lo) = N3.frac (1588676286425) 1099511627776 := root129_rdn_cert (1588676286425 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1588676286427 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 415909677076126490439262890099206250510302106786170878888827096635256998845741193284046405554566391712981324515032164358316849417692104548638520239411784579257458715938258943 rfl
  have hInt17 : (2367213889106094642301424334432899147524643942795769684525581926477810709223796151345094851709394396354437307693944548623895278800871862018130234965130004129868943775890563719 : Int) * 1099511627776 ≤ (1588676286427 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1222422322175892515502338553163007125174127237258383048247560233096857966254798421435030275654548638941037460890811651181796387483523534674552407819070903420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G038082P04AtanPositive.hi) = N3.frac (1588676286427) 1099511627776 := root129_rup_cert (1588676286427 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P04AtanValue.lo = N3.frac (1588676286425) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G038082P04AtanValue.hi = N3.frac (1588676286427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1588676286425 : Int) * 1099511627776 = (1588676286425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P04AtanPositive.lo) = q11EdgeS002G038082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1588676286427 : Int) * 1099511627776 = (1588676286427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P04AtanPositive.hi) = q11EdgeS002G038082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P04 : EV := ⟨⟨((-570562081733 : Rat) / 1099511627776), ((-570562080051 : Rat) / 1099511627776)⟩, ⟨((549532495777 : Rat) / 1099511627776), ((1099064993609 : Rat) / 2199023255552)⟩, ⟨((1588676286425 : Rat) / 1099511627776), ((1588676286427 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G038082P04AtU_exact : edge q11EdgeS002G038082P04U q11EdgeS002G038082Y = q11EdgeS002G038082P04 := by
  refine q11Edge082_exact q11EdgeS002G038082P04U q11EdgeS002G038082Y q11EdgeS002G038082P04LogArgument q11EdgeS002G038082P04AtanArgument q11EdgeS002G038082P04LogValue q11EdgeS002G038082P04AtanValue q11EdgeS002G038082P04
    q11EdgeS002G038082P04LogArgument_exact q11EdgeS002G038082P04AtanArgument_exact q11EdgeS002G038082P04LogValue_exact q11EdgeS002G038082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P04U = N3.frac (2061153222494698382059) (1260383001005667205000) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (2061153222494698382059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2061153222494698382059 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P04LogValue.lo = N3.frac (549532495777) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G038082P04LogValue.hi = N3.frac (1099064993609) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (549532495777 : Int) * (1099511627776 : Int) = (549532495777 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.lo) = N3.frac (549532495777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1099064993609 : Int) * (2199023255552 : Int) = (1099064993609 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.hi) = N3.frac (1099064993609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P04AtanValue.lo = N3.frac (1588676286425) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G038082P04AtanValue.hi = N3.frac (1588676286427) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((549532495777 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-549979131999 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.lo) - (1 : Rat)) = N3.frac (-549979131999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2061153222494698382059 : Int) * (-549979131999 : Int) * (1385805765056940993570490286080000 : Int) = (-1133591260224575937544118494405941 : Int) * 1260383001005667205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1133591260224575937544118494405941) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (1588676286425 : Int) * (4330643015802940604907782144 : Int) = (1295201598094923515697265625 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.lo) = N3.frac (1295201598094923515697265625) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1133591260224575937544118494405941 : Int) * 4330643015802940604907782144 + (1295201598094923515697265625 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (-719126748834200412520993494405941 : Int) * 1385805765056940993570490286080000 * 4330643015802940604907782144 := rfl
  have hBridge57 : ((q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.lo)) = N3.frac (-719126748834200412520993494405941) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1099064993609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1099958261943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1099958261943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2061153222494698382059 : Int) * (-1099958261943 : Int) * (2771611530113881987140980572160000 : Int) = (-2267182516213482002861631813680637 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2267182516213482002861631813680637) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (1588676286427 : Int) * (4330643015802940604907782144 : Int) = (1295201598096554057563046875 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.hi) = N3.frac (1295201598096554057563046875) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2267182516213482002861631813680637 : Int) * 4330643015802940604907782144 + (1295201598096554057563046875 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (-1438253493431687406021281813680637 : Int) * 2771611530113881987140980572160000 * 4330643015802940604907782144 := rfl
  have hBridge77 : ((q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.hi)) = N3.frac (-1438253493431687406021281813680637) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-570562081733 : Int) * 1385805765056940993570490286080000 ≤ (-719126748834200412520993494405941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526556662156057296276973141622784 rfl
  have hInt80 : (-719126748834200412520993494405941 : Int) * 1099511627776 < ((-570562081733 : Int)+1) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859249102900883697293517144457215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.lo))) = N3.frac (-570562081733) 1099511627776 := root129_rdn_cert (-570562081733 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-570562080051 : Int)-1) * 2771611530113881987140980572160000 < (-1438253493431687406021281813680637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289798970754401164507948869746687 rfl
  have hInt84 : (-1438253493431687406021281813680637 : Int) * 1099511627776 ≤ (-570562080051 : Int) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2481812559359480822633031702413312 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.hi))) = N3.frac (-570562080051) 1099511627776 := root129_rup_cert (-570562080051 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P04.g.lo = N3.frac (-570562081733) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-570562081733 : Int) * 1099511627776 = (-570562081733 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.lo))) = q11EdgeS002G038082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P04.g.hi = N3.frac (-570562080051) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-570562080051 : Int) * 1099511627776 = (-570562080051 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P04AtanValue.hi))) = q11EdgeS002G038082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P04.l.lo = N3.frac (549532495777) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (549532495777 : Int) * 1099511627776 = (549532495777 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.lo) = q11EdgeS002G038082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P04.l.hi = N3.frac (1099064993609) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1099064993609 : Int) * 2199023255552 = (1099064993609 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P04LogValue.hi) = q11EdgeS002G038082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P04.a.lo = N3.frac (1588676286425) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1588676286425 : Int) * 1099511627776 = (1588676286425 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G038082P04AtanValue.lo = q11EdgeS002G038082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P04.a.hi = N3.frac (1588676286427) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1588676286427 : Int) * 1099511627776 = (1588676286427 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G038082P04AtanValue.hi = q11EdgeS002G038082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P04_exact : edge (q11EdgeS002G038082X - pinnedEdge 4) q11EdgeS002G038082Y = q11EdgeS002G038082P04 := by
  rw [q11EdgeS002G038082P04U_exact]
  exact q11EdgeS002G038082P04AtU_exact

end Li2Lean.P0.Q11Data
end
