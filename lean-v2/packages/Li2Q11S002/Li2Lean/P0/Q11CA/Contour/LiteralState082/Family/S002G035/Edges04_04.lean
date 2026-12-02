/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P04U : Rat := ((8246491759544250479051 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082P04LogArgument : Rat := ((69038889636021030876970455865365242989860601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082P04AtanArgument : Rat := ((8246491759544250479051 : Rat) / 1016987362650000000000)
theorem q11EdgeS002G035082P04U_exact : q11EdgeS002G035082X - pinnedEdge 4 = q11EdgeS002G035082P04U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (24 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (8246491759544250479051 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 4) = N3.frac (8246491759544250479051) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P04U = N3.frac (8246491759544250479051) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8246491759544250479051 : Int) * 5039444834987502245000 = (8246491759544250479051 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 4) = q11EdgeS002G035082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P04LogArgument_exact : q11EdgeS002G035082P04U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P04LogArgument := by
  have hBridge1 : q11EdgeS002G035082P04U = N3.frac (8246491759544250479051) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8246491759544250479051 : Int) * (8246491759544250479051 : Int) * (25396004244882213731232465343880040025000000 : Int) = (68004626340231228261947955865365242989860601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082P04U * q11EdgeS002G035082P04U) = N3.frac (68004626340231228261947955865365242989860601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04U ^ 2) = (q11EdgeS002G035082P04U * q11EdgeS002G035082P04U) := pow_two q11EdgeS002G035082P04U
  have hBridge8 : (q11EdgeS002G035082P04U ^ 2) = N3.frac (68004626340231228261947955865365242989860601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68004626340231228261947955865365242989860601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (69038889636021030876970455865365242989860601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P04U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (69038889636021030876970455865365242989860601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P04LogArgument = N3.frac (69038889636021030876970455865365242989860601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69038889636021030876970455865365242989860601 : Int) * 25396004244882213731232465343880040025000000 = (69038889636021030876970455865365242989860601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082P04U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P04AtanArgument_exact : q11EdgeS002G035082P04U / q11EdgeS002G035082Y = q11EdgeS002G035082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P04U = N3.frac (8246491759544250479051) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8246491759544250479051 : Int) * 1007888966997500449 * (1016987362650000000000 : Int) = (8246491759544250479051 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P04U / q11EdgeS002G035082Y) = N3.frac (8246491759544250479051) (1016987362650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P04AtanArgument = N3.frac (8246491759544250479051) (1016987362650000000000) := rfl
  have hInt10 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8246491759544250479051 : Int) * 1016987362650000000000 = (8246491759544250479051 : Int) * 1016987362650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P04U / q11EdgeS002G035082Y) = q11EdgeS002G035082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P04LogK : Int := 2
def q11EdgeS002G035082P04LogDown : Rat := ((373626994583 : Rat) / 549755813888)
def q11EdgeS002G035082P04LogUp : Rat := ((747253989167 : Rat) / 1099511627776)
def q11EdgeS002G035082P04LogY : Rat := ((-176128819305 : Rat) / 923382808471)
theorem q11EdgeS002G035082P04LogK_exact : logRed q11EdgeS002G035082P04LogArgument = q11EdgeS002G035082P04LogK := by
  have hBridge1 : q11EdgeS002G035082P04LogArgument = N3.frac (69038889636021030876970455865365242989860601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5388211308567933204594380329512462176499401 : Int) * 69038889636021030876970455865365242989860601 + (-14647821061958848035237252839945585650082686 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P04LogArgument.num = (69038889636021030876970455865365242989860601 : Int) ∧ q11EdgeS002G035082P04LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (5388211308567933204594380329512462176499401) (-14647821061958848035237252839945585650082686) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69038889636021030876970455865365242989860601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69038889636021030876970455865365242989860601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69038889636021030876970455865365242989860601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50792008489764427462464930687760080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69038889636021030876970455865365242989860601 : Int) * 1 * (50792008489764427462464930687760080050000000 : Int) = (69038889636021030876970455865365242989860601 : Int) * 25396004244882213731232465343880040025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P04LogArgument / pow2z (1 : Int)) = N3.frac (69038889636021030876970455865365242989860601) (50792008489764427462464930687760080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50792008489764427462464930687760080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50792008489764427462464930687760080049999999 rfl
  have hInt41 : (4 : Int) * 50792008489764427462464930687760080050000000 < (69038889636021030876970455865365242989860601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3948634949005382781051644845055408769581802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G035082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69038889636021030876970455865365242989860601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G035082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G035082P04LogDown_exact : rdn (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK) = q11EdgeS002G035082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogArgument = N3.frac (69038889636021030876970455865365242989860601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69038889636021030876970455865365242989860601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (69038889636021030876970455865365242989860601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK) = N3.frac (69038889636021030876970455865365242989860601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101584016979528854924929861375520160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747253989166 : Int) * 101584016979528854924929861375520160100000000 ≤ (69038889636021030876970455865365242989860601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89484821449418344375681447575416992239653376 rfl
  have hInt18 : (69038889636021030876970455865365242989860601 : Int) * 1099511627776 < ((747253989166 : Int)+1) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12099195530110510549248413800103167860346623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK)) = N3.frac (747253989166) 1099511627776 := root129_rdn_cert (747253989166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P04LogDown = N3.frac (373626994583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747253989166 : Int) * 549755813888 = (373626994583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK)) = q11EdgeS002G035082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P04LogUp_exact : rup (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK) = q11EdgeS002G035082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogArgument = N3.frac (69038889636021030876970455865365242989860601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69038889636021030876970455865365242989860601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (69038889636021030876970455865365242989860601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK) = N3.frac (69038889636021030876970455865365242989860601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101584016979528854924929861375520160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747253989167 : Int)-1) * 101584016979528854924929861375520160100000000 < (69038889636021030876970455865365242989860601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89484821449418344375681447575416992239653375 rfl
  have hInt18 : (69038889636021030876970455865365242989860601 : Int) * 1099511627776 ≤ (747253989167 : Int) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12099195530110510549248413800103167860346624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK)) = N3.frac (747253989167) 1099511627776 := root129_rup_cert (747253989167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P04LogUp = N3.frac (747253989167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747253989167 : Int) * 1099511627776 = (747253989167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P04LogArgument / pow2z q11EdgeS002G035082P04LogK)) = q11EdgeS002G035082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P04LogY_exact : logCoordinate q11EdgeS002G035082P04LogDown = q11EdgeS002G035082P04LogY := by
  have hBridge1 : q11EdgeS002G035082P04LogDown = N3.frac (373626994583) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((373626994583 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-176128819305 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P04LogDown - (1 : Rat)) = N3.frac (-176128819305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((373626994583 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923382808471 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P04LogDown + (1 : Rat)) = N3.frac (923382808471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-176128819305 : Int) * 549755813888 * (923382808471 : Int) = (-176128819305 : Int) * 549755813888 * (923382808471 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P04LogDown - (1 : Rat)) / (q11EdgeS002G035082P04LogDown + (1 : Rat))) = N3.frac (-176128819305) (923382808471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P04LogDown = ((q11EdgeS002G035082P04LogDown - (1 : Rat)) / (q11EdgeS002G035082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P04LogDown = N3.frac (-176128819305) (923382808471) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt23 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-176128819305 : Int) * 923382808471 = (-176128819305 : Int) * 923382808471 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P04LogDown = q11EdgeS002G035082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P04LogH0 : Rat := ((35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452 : Rat) / 34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477)
def q11EdgeS002G035082P04LogH1 : Rat := ((41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477 : Rat) / 122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991)
def q11EdgeS002G035082P04LogH2 : Rat := ((49005413711431968047483212990433059903891441254061408663127971636754986592 : Rat) / 238644504072887436565297458689984728008422794912593666517029994910408113585)
def q11EdgeS002G035082P04LogH3 : Rat := ((8229896149787254370390220969295264037043664256791 : Rat) / 55978062614717834912399324800308915101857929958637)
def q11EdgeS002G035082P04LogH4 : Rat := ((9658186169685666229083476 : Rat) / 84410945286999355466426259)
def q11EdgeS002G035082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P04LogP1 : Rat := ((31021360989773340683025 : Rat) / 852635810979791469357841)
def q11EdgeS002G035082P04LogP2 : Rat := ((962324837657831219112794754835471573523150625 : Rat) / 726987826165166687174017205198817079244908181281)
def q11EdgeS002G035082P04LogP3 : Rat := ((29852626178408608458178191834645774114530611094912332934987455640625 : Rat) / 619855854734772562507266126467492800021877389383360172771506480286774321)
def q11EdgeS002G035082P04LogP4 : Rat := ((926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625 : Rat) / 528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961)
def q11EdgeS002G035082P04LogP5 : Rat := ((28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625 : Rat) / 450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201)
def q11EdgeS002G035082P04LogP6 : Rat := ((891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625 : Rat) / 384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041)
theorem q11EdgeS002G035082P04LogH6_exact : hsum (q11EdgeS002G035082P04LogY ^ 2) 6 0 = q11EdgeS002G035082P04LogH6 := by
  have hBridge1 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt2 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge6 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge8 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P04LogH5_exact : hsum (q11EdgeS002G035082P04LogY ^ 2) 5 1 = q11EdgeS002G035082P04LogH5 := by
  have hBridge1 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt2 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge6 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge8 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31021360989773340683025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 852635810979791469357841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH6)) = q11EdgeS002G035082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 5 0 q11EdgeS002G035082P04LogH6 q11EdgeS002G035082P04LogH5 q11EdgeS002G035082P04LogH6_exact hBridge32
theorem q11EdgeS002G035082P04LogH4_exact : hsum (q11EdgeS002G035082P04LogY ^ 2) 4 2 = q11EdgeS002G035082P04LogH4 := by
  have hBridge1 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt2 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge6 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge8 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogH4 = N3.frac (9658186169685666229083476) (84410945286999355466426259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9378993920777706162936251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31021360989773340683025 : Int) * (1 : Int) * (9378993920777706162936251 : Int) = (31021360989773340683025 : Int) * 852635810979791469357841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH5) = N3.frac (31021360989773340683025) (9378993920777706162936251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9378993920777706162936251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84410945286999355466426259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9378993920777706162936251 + (31021360989773340683025 : Int) * 9) * (84410945286999355466426259 : Int) = (9658186169685666229083476 : Int) * 9 * 9378993920777706162936251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH5)) = N3.frac (9658186169685666229083476) (84410945286999355466426259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84410945286999355466426259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84410945286999355466426259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9658186169685666229083476 : Int) * 84410945286999355466426259 = (9658186169685666229083476 : Int) * 84410945286999355466426259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH5)) = q11EdgeS002G035082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 4 1 q11EdgeS002G035082P04LogH5 q11EdgeS002G035082P04LogH4 q11EdgeS002G035082P04LogH5_exact hBridge32
theorem q11EdgeS002G035082P04LogH3_exact : hsum (q11EdgeS002G035082P04LogY ^ 2) 3 3 = q11EdgeS002G035082P04LogH3 := by
  have hBridge1 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt2 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge6 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge8 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogH3 = N3.frac (8229896149787254370390220969295264037043664256791) (55978062614717834912399324800308915101857929958637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P04LogH4 = N3.frac (9658186169685666229083476) (84410945286999355466426259) := rfl
  have hInt19 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84410945286999355466426259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7996866087816833558914189257186987871693989994091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31021360989773340683025 : Int) * (9658186169685666229083476 : Int) * (7996866087816833558914189257186987871693989994091 : Int) = (33290008852917258782290244586896595049953466100 : Int) * 852635810979791469357841 * 84410945286999355466426259 := rfl
  have hBridge23 : ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH4) = N3.frac (33290008852917258782290244586896595049953466100) (7996866087816833558914189257186987871693989994091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7996866087816833558914189257186987871693989994091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55978062614717834912399324800308915101857929958637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7996866087816833558914189257186987871693989994091 + (33290008852917258782290244586896595049953466100 : Int) * 7) * (55978062614717834912399324800308915101857929958637 : Int) = (8229896149787254370390220969295264037043664256791 : Int) * 7 * 7996866087816833558914189257186987871693989994091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH4)) = N3.frac (8229896149787254370390220969295264037043664256791) (55978062614717834912399324800308915101857929958637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55978062614717834912399324800308915101857929958637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55978062614717834912399324800308915101857929958637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8229896149787254370390220969295264037043664256791 : Int) * 55978062614717834912399324800308915101857929958637 = (8229896149787254370390220969295264037043664256791 : Int) * 55978062614717834912399324800308915101857929958637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH4)) = q11EdgeS002G035082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 3 2 q11EdgeS002G035082P04LogH4 q11EdgeS002G035082P04LogH3 q11EdgeS002G035082P04LogH4_exact hBridge32
theorem q11EdgeS002G035082P04LogH2_exact : hsum (q11EdgeS002G035082P04LogY ^ 2) 2 4 = q11EdgeS002G035082P04LogH2 := by
  have hBridge1 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt2 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge6 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge8 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogH2 = N3.frac (49005413711431968047483212990433059903891441254061408663127971636754986592) (238644504072887436565297458689984728008422794912593666517029994910408113585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P04LogH3 = N3.frac (8229896149787254370390220969295264037043664256791) (55978062614717834912399324800308915101857929958637) := rfl
  have hInt19 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55978062614717834912399324800308915101857929958637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47728900814577487313059491737996945601684558982518733303405998982081622717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31021360989773340683025 : Int) * (8229896149787254370390220969295264037043664256791 : Int) * (47728900814577487313059491737996945601684558982518733303405998982081622717 : Int) = (255302579370896146884744250487222860441376454308535071944394530934672775 : Int) * 852635810979791469357841 * 55978062614717834912399324800308915101857929958637 := rfl
  have hBridge23 : ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH3) = N3.frac (255302579370896146884744250487222860441376454308535071944394530934672775) (47728900814577487313059491737996945601684558982518733303405998982081622717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47728900814577487313059491737996945601684558982518733303405998982081622717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238644504072887436565297458689984728008422794912593666517029994910408113585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47728900814577487313059491737996945601684558982518733303405998982081622717 + (255302579370896146884744250487222860441376454308535071944394530934672775 : Int) * 5) * (238644504072887436565297458689984728008422794912593666517029994910408113585 : Int) = (49005413711431968047483212990433059903891441254061408663127971636754986592 : Int) * 5 * 47728900814577487313059491737996945601684558982518733303405998982081622717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH3)) = N3.frac (49005413711431968047483212990433059903891441254061408663127971636754986592) (238644504072887436565297458689984728008422794912593666517029994910408113585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238644504072887436565297458689984728008422794912593666517029994910408113585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238644504072887436565297458689984728008422794912593666517029994910408113585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49005413711431968047483212990433059903891441254061408663127971636754986592 : Int) * 238644504072887436565297458689984728008422794912593666517029994910408113585 = (49005413711431968047483212990433059903891441254061408663127971636754986592 : Int) * 238644504072887436565297458689984728008422794912593666517029994910408113585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH3)) = q11EdgeS002G035082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 2 3 q11EdgeS002G035082P04LogH3 q11EdgeS002G035082P04LogH2 q11EdgeS002G035082P04LogH3_exact hBridge32
theorem q11EdgeS002G035082P04LogH1_exact : hsum (q11EdgeS002G035082P04LogY ^ 2) 1 5 = q11EdgeS002G035082P04LogH1 := by
  have hBridge1 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt2 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge6 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge8 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogH1 = N3.frac (41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477) (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P04LogH2 = N3.frac (49005413711431968047483212990433059903891441254061408663127971636754986592) (238644504072887436565297458689984728008422794912593666517029994910408113585) := rfl
  have hInt19 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238644504072887436565297458689984728008422794912593666517029994910408113585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40695370053211305562884733821395978422576163344156803941475128995173212361514059651540271227673997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31021360989773340683025 : Int) * (49005413711431968047483212990433059903891441254061408663127971636754986592 : Int) * (40695370053211305562884733821395978422576163344156803941475128995173212361514059651540271227673997 : Int) = (304042925839103847405442348302891759656944220069268393709522442875593331466967557602726399400160 : Int) * 852635810979791469357841 * 238644504072887436565297458689984728008422794912593666517029994910408113585 := rfl
  have hBridge23 : ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH2) = N3.frac (304042925839103847405442348302891759656944220069268393709522442875593331466967557602726399400160) (40695370053211305562884733821395978422576163344156803941475128995173212361514059651540271227673997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40695370053211305562884733821395978422576163344156803941475128995173212361514059651540271227673997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40695370053211305562884733821395978422576163344156803941475128995173212361514059651540271227673997 + (304042925839103847405442348302891759656944220069268393709522442875593331466967557602726399400160 : Int) * 3) * (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 : Int) = (41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477 : Int) * 3 * 40695370053211305562884733821395978422576163344156803941475128995173212361514059651540271227673997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH2)) = N3.frac (41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477) (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477 : Int) * 122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 = (41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477 : Int) * 122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH2)) = q11EdgeS002G035082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 1 4 q11EdgeS002G035082P04LogH2 q11EdgeS002G035082P04LogH1 q11EdgeS002G035082P04LogH2_exact hBridge32
theorem q11EdgeS002G035082P04LogH0_exact : hsum (q11EdgeS002G035082P04LogY ^ 2) 0 6 = q11EdgeS002G035082P04LogH0 := by
  have hBridge1 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt2 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge6 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge8 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P04LogH0 = N3.frac (35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452) (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P04LogH1 = N3.frac (41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477) (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991) := rfl
  have hInt19 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31021360989773340683025 : Int) * (41607498830728617105101060866304653701546996004364609122603696323799992355914962324348450425874477 : Int) * (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) = (430240413703201536224939240023656760516108189967075202519108031982114427863238594433986946915517236419674624392031550975 : Int) * 852635810979791469357841 * 122086110159633916688654201464187935267728490032470411824425386985519637084542178954620813683021991 := rfl
  have hBridge23 : ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH1) = N3.frac (430240413703201536224939240023656760516108189967075202519108031982114427863238594433986946915517236419674624392031550975) (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 + (430240413703201536224939240023656760516108189967075202519108031982114427863238594433986946915517236419674624392031550975 : Int) * 1) * (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) = (35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452 : Int) * 1 * 34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH1)) = N3.frac (35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452) (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452 : Int) * 34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 = (35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452 : Int) * 34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P04LogY ^ 2) * q11EdgeS002G035082P04LogH1)) = q11EdgeS002G035082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 0 5 q11EdgeS002G035082P04LogH1 q11EdgeS002G035082P04LogH0 q11EdgeS002G035082P04LogH1_exact hBridge32
theorem q11EdgeS002G035082P04LogP0_exact : (q11EdgeS002G035082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P04LogP0 := by
  have hBridge1 : q11EdgeS002G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P04LogP1_exact : (q11EdgeS002G035082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P04LogP1 := by
  have hBridge1 : q11EdgeS002G035082P04LogP1 = N3.frac (31021360989773340683025) (852635810979791469357841) := rfl
  have hBridge2 : q11EdgeS002G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt4 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge8 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge10 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31021360989773340683025 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 1 * 852635810979791469357841 := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogP0 * (q11EdgeS002G035082P04LogY ^ 2)) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31021360989773340683025 : Int) * 852635810979791469357841 = (31021360989773340683025 : Int) * 852635810979791469357841 := rfl
  have hBridge19 : (q11EdgeS002G035082P04LogP0 * (q11EdgeS002G035082P04LogY ^ 2)) = q11EdgeS002G035082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 0 q11EdgeS002G035082P04LogP0 q11EdgeS002G035082P04LogP1 q11EdgeS002G035082P04LogP0_exact hBridge19
theorem q11EdgeS002G035082P04LogP2_exact : (q11EdgeS002G035082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P04LogP2 := by
  have hBridge1 : q11EdgeS002G035082P04LogP2 = N3.frac (962324837657831219112794754835471573523150625) (726987826165166687174017205198817079244908181281) := rfl
  have hBridge2 : q11EdgeS002G035082P04LogP1 = N3.frac (31021360989773340683025) (852635810979791469357841) := rfl
  have hBridge3 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt4 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge8 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge10 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge9.trans hBridge8
  have hInt11 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (726987826165166687174017205198817079244908181281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31021360989773340683025 : Int) * (31021360989773340683025 : Int) * (726987826165166687174017205198817079244908181281 : Int) = (962324837657831219112794754835471573523150625 : Int) * 852635810979791469357841 * 852635810979791469357841 := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogP1 * (q11EdgeS002G035082P04LogY ^ 2)) = N3.frac (962324837657831219112794754835471573523150625) (726987826165166687174017205198817079244908181281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (726987826165166687174017205198817079244908181281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (726987826165166687174017205198817079244908181281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (962324837657831219112794754835471573523150625 : Int) * 726987826165166687174017205198817079244908181281 = (962324837657831219112794754835471573523150625 : Int) * 726987826165166687174017205198817079244908181281 := rfl
  have hBridge19 : (q11EdgeS002G035082P04LogP1 * (q11EdgeS002G035082P04LogY ^ 2)) = q11EdgeS002G035082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 1 q11EdgeS002G035082P04LogP1 q11EdgeS002G035082P04LogP2 q11EdgeS002G035082P04LogP1_exact hBridge19
theorem q11EdgeS002G035082P04LogP3_exact : (q11EdgeS002G035082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P04LogP3 := by
  have hBridge1 : q11EdgeS002G035082P04LogP3 = N3.frac (29852626178408608458178191834645774114530611094912332934987455640625) (619855854734772562507266126467492800021877389383360172771506480286774321) := rfl
  have hBridge2 : q11EdgeS002G035082P04LogP2 = N3.frac (962324837657831219112794754835471573523150625) (726987826165166687174017205198817079244908181281) := rfl
  have hBridge3 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt4 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge8 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge10 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge9.trans hBridge8
  have hInt11 : (726987826165166687174017205198817079244908181281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619855854734772562507266126467492800021877389383360172771506480286774321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (962324837657831219112794754835471573523150625 : Int) * (31021360989773340683025 : Int) * (619855854734772562507266126467492800021877389383360172771506480286774321 : Int) = (29852626178408608458178191834645774114530611094912332934987455640625 : Int) * 726987826165166687174017205198817079244908181281 * 852635810979791469357841 := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogP2 * (q11EdgeS002G035082P04LogY ^ 2)) = N3.frac (29852626178408608458178191834645774114530611094912332934987455640625) (619855854734772562507266126467492800021877389383360172771506480286774321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619855854734772562507266126467492800021877389383360172771506480286774321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619855854734772562507266126467492800021877389383360172771506480286774321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29852626178408608458178191834645774114530611094912332934987455640625 : Int) * 619855854734772562507266126467492800021877389383360172771506480286774321 = (29852626178408608458178191834645774114530611094912332934987455640625 : Int) * 619855854734772562507266126467492800021877389383360172771506480286774321 := rfl
  have hBridge19 : (q11EdgeS002G035082P04LogP2 * (q11EdgeS002G035082P04LogY ^ 2)) = q11EdgeS002G035082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 2 q11EdgeS002G035082P04LogP2 q11EdgeS002G035082P04LogP3 q11EdgeS002G035082P04LogP2_exact hBridge19
theorem q11EdgeS002G035082P04LogP4_exact : (q11EdgeS002G035082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P04LogP4 := by
  have hBridge1 : q11EdgeS002G035082P04LogP4 = N3.frac (926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625) (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961) := rfl
  have hBridge2 : q11EdgeS002G035082P04LogP3 = N3.frac (29852626178408608458178191834645774114530611094912332934987455640625) (619855854734772562507266126467492800021877389383360172771506480286774321) := rfl
  have hBridge3 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt4 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge8 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge10 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge9.trans hBridge8
  have hInt11 : (619855854734772562507266126467492800021877389383360172771506480286774321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29852626178408608458178191834645774114530611094912332934987455640625 : Int) * (31021360989773340683025 : Int) * (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 : Int) = (926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625 : Int) * 619855854734772562507266126467492800021877389383360172771506480286774321 * 852635810979791469357841 := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogP3 * (q11EdgeS002G035082P04LogY ^ 2)) = N3.frac (926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625) (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625 : Int) * 528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 = (926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625 : Int) * 528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 := rfl
  have hBridge19 : (q11EdgeS002G035082P04LogP3 * (q11EdgeS002G035082P04LogY ^ 2)) = q11EdgeS002G035082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 3 q11EdgeS002G035082P04LogP3 q11EdgeS002G035082P04LogP4 q11EdgeS002G035082P04LogP3_exact hBridge19
theorem q11EdgeS002G035082P04LogP5_exact : (q11EdgeS002G035082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P04LogP5 := by
  have hBridge1 : q11EdgeS002G035082P04LogP5 = N3.frac (28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625) (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201) := rfl
  have hBridge2 : q11EdgeS002G035082P04LogP4 = N3.frac (926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625) (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961) := rfl
  have hBridge3 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt4 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge8 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge10 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge9.trans hBridge8
  have hInt11 : (528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (926069093173171210845204906962426070770770357878704988645809876268891780443052826437890625 : Int) * (31021360989773340683025 : Int) * (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 : Int) = (28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625 : Int) * 528511299392354617699801737940207511981508614859179271967209467469781978720961813656367158800961 * 852635810979791469357841 := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogP4 * (q11EdgeS002G035082P04LogY ^ 2)) = N3.frac (28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625) (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625 : Int) * 450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 = (28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625 : Int) * 450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 := rfl
  have hBridge19 : (q11EdgeS002G035082P04LogP4 * (q11EdgeS002G035082P04LogY ^ 2)) = q11EdgeS002G035082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 4 q11EdgeS002G035082P04LogP4 q11EdgeS002G035082P04LogP5 q11EdgeS002G035082P04LogP4_exact hBridge19
theorem q11EdgeS002G035082P04LogP6_exact : (q11EdgeS002G035082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P04LogP6 := by
  have hBridge1 : q11EdgeS002G035082P04LogP6 = N3.frac (891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625) (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041) := rfl
  have hBridge2 : q11EdgeS002G035082P04LogP5 = N3.frac (28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625) (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201) := rfl
  have hBridge3 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hInt4 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge8 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge10 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge9.trans hBridge8
  have hInt11 : (450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28727923640796986526574215807355875650901332896956962265384155840020541831616947594174206875737463238677744140625 : Int) * (31021360989773340683025 : Int) * (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 : Int) = (891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625 : Int) * 450627660369383649873567741798938278123942008887893577372977449000692461773093641055557843644419947098967937274203685201 * 852635810979791469357841 := rfl
  have hBridge15 : (q11EdgeS002G035082P04LogP5 * (q11EdgeS002G035082P04LogY ^ 2)) = N3.frac (891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625) (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625 : Int) * 384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 = (891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625 : Int) * 384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 := rfl
  have hBridge19 : (q11EdgeS002G035082P04LogP5 * (q11EdgeS002G035082P04LogY ^ 2)) = q11EdgeS002G035082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04LogY ^ 2) 5 q11EdgeS002G035082P04LogP5 q11EdgeS002G035082P04LogP6 q11EdgeS002G035082P04LogP5_exact hBridge19
def q11EdgeS002G035082P04LogPositive : QI := ⟨((1099597515503 : Rat) / 1099511627776), ((274899379381 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P04LogPositive_exact : logPos q11EdgeS002G035082P04LogArgument q11EdgeS002G035082P04LogK = q11EdgeS002G035082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P04LogArgument q11EdgeS002G035082P04LogK q11EdgeS002G035082P04LogDown q11EdgeS002G035082P04LogUp q11EdgeS002G035082P04LogY q11EdgeS002G035082P04LogH0 q11EdgeS002G035082P04LogP6 q11EdgeS002G035082P04LogPositive
    q11EdgeS002G035082P04LogDown_exact q11EdgeS002G035082P04LogUp_exact q11EdgeS002G035082P04LogY_exact q11EdgeS002G035082P04LogH0_exact q11EdgeS002G035082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P04LogDown = N3.frac (373626994583) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082P04LogUp = N3.frac (747253989167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P04LogY = N3.frac (-176128819305) (923382808471) := rfl
  have hBridge7 : q11EdgeS002G035082P04LogH0 = N3.frac (35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452) (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477) := rfl
  have hBridge8 : q11EdgeS002G035082P04LogP6 = N3.frac (891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625) (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (373626994583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373626994582 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923382808471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923382808470 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-176128819305 : Int) * 1 < (0 : Int) * 923382808471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176128819304 rfl
  have hBridge16 : q11EdgeS002G035082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082P04LogY) = N3.frac (176128819305) (923382808471) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176128819305) (923382808471))
  have hInt18 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-176128819305 : Int) * (35128570262145742576489655358541904176059642874334880660238371605035433984391448955711940907535853163040205794505715311452 : Int) * (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 : Int) = (-6187153604144463975829591649846352028895833746716559017865863250650728780359137703507719387734219994562121110830511093880501105180860 : Int) * 923382808471 * 34698329848442541040264716118518247415543534684367805457719263573053319556528210361277953960620335926620531170113683760477 := rfl
  have hBridge22 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0) = N3.frac (-6187153604144463975829591649846352028895833746716559017865863250650728780359137703507719387734219994562121110830511093880501105180860) (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6187153604144463975829591649846352028895833746716559017865863250650728780359137703507719387734219994562121110830511093880501105180860 : Int) * (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 : Int) = (-12374307208288927951659183299692704057791667493433118035731726501301457560718275407015438775468439989124242221661022187761002210361720 : Int) * 1 * 32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) = N3.frac (-12374307208288927951659183299692704057791667493433118035731726501301457560718275407015438775468439989124242221661022187761002210361720) (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354783325199975250377989606527798167122926615319886213336798992973081359212756936721596202671942793592746949190513979762866414261854705422199267677723328311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176128819305 : Int) * (891179289747806958794491976375399326522619935712878069270748716216651095725299113339266379637662024374259829148087580329702129150390625 : Int) * (354783325199975250377989606527798167122926615319886213336798992973081359212756936721596202671942793592746949190513979762866414261854705422199267677723328311 : Int) = (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625 : Int) * 923382808471 * 384221280648975464997310370667053812570814367597617916878436136232826568985780405312997371475342685422686085310382813171973317980439671185011041 := rfl
  have hBridge32 : ((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) = N3.frac (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625) (354783325199975250377989606527798167122926615319886213336798992973081359212756936721596202671942793592746949190513979762866414261854705422199267677723328311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923382808471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-176128819305 : Int) * (-176128819305 : Int) * (852635810979791469357841 : Int) = (31021360989773340683025 : Int) * 923382808471 * 923382808471 := rfl
  have hBridge37 : (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) = N3.frac (31021360989773340683025) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082P04LogY ^ 2) = (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogY) := pow_two q11EdgeS002G035082P04LogY
  have hBridge39 : (q11EdgeS002G035082P04LogY ^ 2) = N3.frac (31021360989773340683025) (852635810979791469357841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 852635810979791469357841 - (31021360989773340683025 : Int) * 1) * (852635810979791469357841 : Int) = (821614449990018128674816 : Int) * 1 * 852635810979791469357841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2)) = N3.frac (821614449990018128674816) (852635810979791469357841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (354783325199975250377989606527798167122926615319886213336798992973081359212756936721596202671942793592746949190513979762866414261854705422199267677723328311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (852635810979791469357841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (341875279980137030537804195279404823272957200478998467871929496977321916383901881800547331653230765077991215470722434171071721323761106088651060278550593536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (821614449990018128674816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625 : Int) * 852635810979791469357841 * (341875279980137030537804195279404823272957200478998467871929496977321916383901881800547331653230765077991215470722434171071721323761106088651060278550593536 : Int) = (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625 : Int) * 354783325199975250377989606527798167122926615319886213336798992973081359212756936721596202671942793592746949190513979762866414261854705422199267677723328311 * (821614449990018128674816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))) = N3.frac (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625) (341875279980137030537804195279404823272957200478998467871929496977321916383901881800547331653230765077991215470722434171071721323761106088651060278550593536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (341875279980137030537804195279404823272957200478998467871929496977321916383901881800547331653230765077991215470722434171071721323761106088651060278550593536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625 : Int) * (170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 : Int) = (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625 : Int) * 1 * 341875279980137030537804195279404823272957200478998467871929496977321916383901881800547331653230765077991215470722434171071721323761106088651060278550593536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2)))) = N3.frac (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625) (170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G035082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G035082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G035082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747253989167 : Int) * 549755813888 - (373626994583 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G035082P04LogUp - q11EdgeS002G035082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747253989166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373626994583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (747253989166 : Int) = (1 : Int) * 1099511627776 * (373626994583 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082P04LogUp - q11EdgeS002G035082P04LogDown) / q11EdgeS002G035082P04LogDown) = N3.frac (1) (747253989166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12374307208288927951659183299692704057791667493433118035731726501301457560718275407015438775468439989124242221661022187761002210361720 : Int) * 170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 - (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625 : Int) * 32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667) * (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) = (-5083454817559013538011254051378434292474739000044036310526812014140652378601525944185441941249075746816818506559032692359214718559839422906715466604715424885 : Int) * 32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 * 170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) = N3.frac (-5083454817559013538011254051378434292474739000044036310526812014140652378601525944185441941249075746816818506559032692359214718559839422906715466604715424885) (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5083454817559013538011254051378434292474739000044036310526812014140652378601525944185441941249075746816818506559032692359214718559839422906715466604715424885 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136) * (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 : Int) = (6276715486949337301451215305961025923315767397720119700916416202593902103411627155722091497445261748987382870171738960133984498625421125520573479397297847897983754399751687 : Int) * 13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) + ((q11EdgeS002G035082P04LogK : Rat) * L2.lo)) = N3.frac (6276715486949337301451215305961025923315767397720119700916416202593902103411627155722091497445261748987382870171738960133984498625421125520573479397297847897983754399751687) (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12374307208288927951659183299692704057791667493433118035731726501301457560718275407015438775468439989124242221661022187761002210361720 : Int) * 170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 + (156962356092349730865536657936295036828321220652364217824084973760583264071231465450408363340463306063674515141143689522204778629602923560791015625 : Int) * 32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667) * (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) = (-5083454793386810699789395498085788970285303328482568330062722469231566419471703277215796261886187792385469372753157360623086532140303513947865238242899018635 : Int) * 32039841264708001331031311462804921389625426435817942744683775244363860488736447125736318676814243525278326243749369171096796730600667 * 170937639990068515268902097639702411636478600239499233935964748488660958191950940900273665826615382538995607735361217085535860661880553044325530139275296768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) = N3.frac (-5083454793386810699789395498085788970285303328482568330062722469231566419471703277215796261886187792385469372753157360623086532140303513947865238242899018635) (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747253989166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5083454793386810699789395498085788970285303328482568330062722469231566419471703277215796261886187792385469372753157360623086532140303513947865238242899018635 : Int) * 747253989166 + (1 : Int) * 13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136) * (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) = (-5083454793369196610778073623563382064341656985084642943793040305122969006027049557007997270939849144240016423068926940077227707818960618535604171081198355339 : Int) * 13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 * 747253989166 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) + ((q11EdgeS002G035082P04LogUp - q11EdgeS002G035082P04LogDown) / q11EdgeS002G035082P04LogDown)) = N3.frac (-5083454793369196610778073623563382064341656985084642943793040305122969006027049557007997270939849144240016423068926940077227707818960618535604171081198355339) (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5083454793369196610778073623563382064341656985084642943793040305122969006027049557007997270939849144240016423068926940077227707818960618535604171081198355339 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136) * (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 : Int) = (6276715498483940862499486878252172573384285529927946095057512991693865412986047588024899523697429950183788389670280086954068276211463735594752088322853398814095763277242873 : Int) * 13162198279235275675705461518257085696008852218441441013069285633626893780780222449321072268649384455502661795622813715586261270964802584413065820724197851136 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) + ((q11EdgeS002G035082P04LogUp - q11EdgeS002G035082P04LogDown) / q11EdgeS002G035082P04LogDown)) + ((q11EdgeS002G035082P04LogK : Rat) * L2.hi)) = N3.frac (6276715498483940862499486878252172573384285529927946095057512991693865412986047588024899523697429950183788389670280086954068276211463735594752088322853398814095763277242873) (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1099597515503 : Int) * 6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 ≤ (6276715486949337301451215305961025923315767397720119700916416202593902103411627155722091497445261748987382870171738960133984498625421125520573479397297847897983754399751687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231420478345707535117854844302996891955114968654407383051070672037210351164779733894541354823179119721427963797910661540515613102932527689273301769873788474779183572058112 rfl
  have hInt115 : (6276715486949337301451215305961025923315767397720119700916416202593902103411627155722091497445261748987382870171738960133984498625421125520573479397297847897983754399751687 : Int) * 1099511627776 < ((1099597515503 : Int)+1) * 6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6044804744830903256901732442768748835588168598031002645916446052371365555960799360668500460290548667059244965786026847798941551167851175358033627210094211525220816427941887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) + ((q11EdgeS002G035082P04LogK : Rat) * L2.lo))) = N3.frac (1099597515503) 1099511627776 := root129_rdn_cert (1099597515503 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1099597517524 : Int)-1) * 6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 < (6276715498483940862499486878252172573384285529927946095057512991693865412986047588024899523697429950183788389670280086954068276211463735594752088322853398814095763277242873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4687206820623173016697045969742460730520681613020028869934919858761093290549073796709274371898753246793971811475706778157897886875630778026182955121276694506475669524840447 rfl
  have hInt119 : (6276715498483940862499486878252172573384285529927946095057512991693865412986047588024899523697429950183788389670280086954068276211463735594752088322853398814095763277242873 : Int) * 1099511627776 ≤ (1099597517524 : Int) * 6276225223176610792019587287071745727543283566685410028967516724408575907125579094563041815113727786780672929583937509339457164270783703047306928979968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1589018402553437775322541317329284997022601953665381159032596865647482616576505297853767443214974539986701118108230731181559277395152925021123973858691305493524330475159552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) + ((q11EdgeS002G035082P04LogUp - q11EdgeS002G035082P04LogDown) / q11EdgeS002G035082P04LogDown)) + ((q11EdgeS002G035082P04LogK : Rat) * L2.hi))) = N3.frac (1099597517524) 1099511627776 := root129_rup_cert (1099597517524 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082P04LogPositive.lo = N3.frac (1099597515503) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G035082P04LogPositive.hi = N3.frac (274899379381) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1099597515503 : Int) * 1099511627776 = (1099597515503 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) + ((q11EdgeS002G035082P04LogK : Rat) * L2.lo))) = q11EdgeS002G035082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1099597517524 : Int) * 274877906944 = (274899379381 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082P04LogY * q11EdgeS002G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P04LogY) * q11EdgeS002G035082P04LogP6) / ((1 : Rat) - (q11EdgeS002G035082P04LogY ^ 2))))) + ((q11EdgeS002G035082P04LogUp - q11EdgeS002G035082P04LogDown) / q11EdgeS002G035082P04LogDown)) + ((q11EdgeS002G035082P04LogK : Rat) * L2.hi))) = q11EdgeS002G035082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082P04LogValue : QI := ⟨((1099597515503 : Rat) / 1099511627776), ((274899379381 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P04LogValue_exact : logI q11EdgeS002G035082P04LogArgument = q11EdgeS002G035082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P04LogArgument q11EdgeS002G035082P04LogK q11EdgeS002G035082P04LogPositive q11EdgeS002G035082P04LogValue q11EdgeS002G035082P04LogK_exact q11EdgeS002G035082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P04LogArgument = N3.frac (69038889636021030876970455865365242989860601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (69038889636021030876970455865365242989860601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69038889636021030876970455865365242989860600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P04LogPositive.lo = N3.frac (1099597515503) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082P04LogPositive.hi = N3.frac (274899379381) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G035082P04LogValue.lo = N3.frac (1099597515503) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082P04LogValue.hi = N3.frac (274899379381) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099597515503 : Int) * 1099511627776 = (1099597515503 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082P04LogPositive.lo = q11EdgeS002G035082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (274899379381 : Int) * 274877906944 = (274899379381 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G035082P04LogPositive.hi = q11EdgeS002G035082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P04AtanMagnitude : Rat := ((8246491759544250479051 : Rat) / 1016987362650000000000)
def q11EdgeS002G035082P04AtanReduced : Rat := ((1016987362650000000000 : Rat) / 8246491759544250479051)
def q11EdgeS002G035082P04AtanRatio : Rat := ((1016987362650000000000 : Rat) / 8246491759544250479051)
def q11EdgeS002G035082P04AtanDown : Rat := ((67797886855 : Rat) / 549755813888)
def q11EdgeS002G035082P04AtanUp : Rat := ((135595773711 : Rat) / 1099511627776)
def q11EdgeS002G035082P04AtanIndex : Nat := 0
theorem q11EdgeS002G035082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P04AtanArgument = q11EdgeS002G035082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P04AtanArgument = N3.frac (8246491759544250479051) (1016987362650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (0 : Int) * 1016987362650000000000 ≤ (8246491759544250479051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8246491759544250479051 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P04AtanMagnitude = N3.frac (8246491759544250479051) (1016987362650000000000) := rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8246491759544250479051 : Int) * 1016987362650000000000 = (8246491759544250479051 : Int) * 1016987362650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082P04AtanArgument = q11EdgeS002G035082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P04AtanMagnitude = q11EdgeS002G035082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P04AtanMagnitude = N3.frac (8246491759544250479051) (1016987362650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (1 : Int) * 1016987362650000000000 < (8246491759544250479051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7229504396894250479050 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1016987362650000000000 * (8246491759544250479051 : Int) = (1016987362650000000000 : Int) * 1 * (8246491759544250479051 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P04AtanMagnitude) = N3.frac (1016987362650000000000) (8246491759544250479051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P04AtanReduced = N3.frac (1016987362650000000000) (8246491759544250479051) := rfl
  have hInt14 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1016987362650000000000 : Int) * 8246491759544250479051 = (1016987362650000000000 : Int) * 8246491759544250479051 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P04AtanMagnitude) = q11EdgeS002G035082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P04AtanIndex_exact : atIdx q11EdgeS002G035082P04AtanReduced = q11EdgeS002G035082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P04AtanReduced = N3.frac (1016987362650000000000) (8246491759544250479051) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8246491759544250479051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8246491759544250479050 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1016987362650000000000 : Int) * 8 < (1 : Int) * 8246491759544250479051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110592858344250479050 rfl
  have hBridge13 : q11EdgeS002G035082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082P04AtanIndex]
theorem q11EdgeS002G035082P04AtanRatio_exact : (q11EdgeS002G035082P04AtanReduced - (q11EdgeS002G035082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P04AtanReduced * ((q11EdgeS002G035082P04AtanIndex : Rat) / 4)) = q11EdgeS002G035082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P04AtanReduced = N3.frac (1016987362650000000000) (8246491759544250479051) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1016987362650000000000 : Int) * 1 - (0 : Int) * 8246491759544250479051) * (8246491759544250479051 : Int) = (1016987362650000000000 : Int) * 8246491759544250479051 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082P04AtanReduced - ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1016987362650000000000) (8246491759544250479051) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1016987362650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8246491759544250479051 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082P04AtanReduced * ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P04AtanReduced * ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1016987362650000000000 : Int) * 1 * (8246491759544250479051 : Int) = (1016987362650000000000 : Int) * 8246491759544250479051 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P04AtanReduced - ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P04AtanReduced * ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1016987362650000000000) (8246491759544250479051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P04AtanRatio = N3.frac (1016987362650000000000) (8246491759544250479051) := rfl
  have hInt35 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8246491759544250479051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1016987362650000000000 : Int) * 8246491759544250479051 = (1016987362650000000000 : Int) * 8246491759544250479051 := rfl
  have hBridge38 : ((q11EdgeS002G035082P04AtanReduced - ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P04AtanReduced * ((q11EdgeS002G035082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P04AtanDown_exact : rdn q11EdgeS002G035082P04AtanRatio = q11EdgeS002G035082P04AtanDown := by
  have hBridge1 : q11EdgeS002G035082P04AtanRatio = N3.frac (1016987362650000000000) (8246491759544250479051) := rfl
  have hInt2 : 0 < (8246491759544250479051 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135595773710 : Int) * 8246491759544250479051 ≤ (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6380804277441508450790 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 < ((135595773710 : Int)+1) * 8246491759544250479051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865687482102742028260 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P04AtanRatio) = N3.frac (135595773710) 1099511627776 := root129_rdn_cert (135595773710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135595773710 : Int) * 549755813888 = (67797886855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P04AtanRatio) = q11EdgeS002G035082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P04AtanUp_exact : rup q11EdgeS002G035082P04AtanRatio = q11EdgeS002G035082P04AtanUp := by
  have hBridge1 : q11EdgeS002G035082P04AtanRatio = N3.frac (1016987362650000000000) (8246491759544250479051) := rfl
  have hInt2 : 0 < (8246491759544250479051 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135595773711 : Int)-1) * 8246491759544250479051 < (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6380804277441508450789 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 ≤ (135595773711 : Int) * 8246491759544250479051 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1865687482102742028261 rfl
  have hBridge5 : (rup q11EdgeS002G035082P04AtanRatio) = N3.frac (135595773711) 1099511627776 := root129_rup_cert (135595773711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P04AtanUp = N3.frac (135595773711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135595773711 : Int) * 1099511627776 = (135595773711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P04AtanRatio) = q11EdgeS002G035082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P04AtanH0 : Rat := ((1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G035082P04AtanH1 : Rat := ((1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G035082P04AtanH2 : Rat := ((18926234636116087395699858826255663783796501109611538982986532330875423637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G035082P04AtanH3 : Rat := ((8937402290011885471899186224197550195254706543839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G035082P04AtanH4 : Rat := ((3283177022782199794322759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G035082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P04AtanP1 : Rat := ((4596553462003381791025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G035082P04AtanP2 : Rat := ((21128303729055274610487459993610536770550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G035082P04AtanP3 : Rat := ((97117377652047984008121228900623667535434213660609830587933140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G035082P04AtanP4 : Rat := ((446405218467211022958765502264044180868145242210697725113432955685485636518265687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G035082P04AtanP5 : Rat := ((2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G035082P04AtanP6 : Rat := ((9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G035082P04AtanH6_exact : hsum (-q11EdgeS002G035082P04AtanDown ^ 2) 6 0 = q11EdgeS002G035082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge8 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (-4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P04AtanH5_exact : hsum (-q11EdgeS002G035082P04AtanDown ^ 2) 5 1 = q11EdgeS002G035082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge8 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (-4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4596553462003381791025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH6)) = q11EdgeS002G035082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P04AtanDown ^ 2) 5 0 q11EdgeS002G035082P04AtanH6 q11EdgeS002G035082P04AtanH5 q11EdgeS002G035082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21fbe2a00e79afdf : q11EdgeS002G035082P04AtanH4 = N3.frac (3283177022782199794322759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanH4_exact : hsum (-q11EdgeS002G035082P04AtanDown ^ 2) 4 2 = q11EdgeS002G035082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge8 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (-4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P04AtanH4 = N3.frac (3283177022782199794322759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21fbe2a00e79afdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4596553462003381791025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4596553462003381791025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH5) = N3.frac (-4596553462003381791025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4596553462003381791025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3283177022782199794322759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH5)) = N3.frac (3283177022782199794322759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3283177022782199794322759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3283177022782199794322759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH5)) = q11EdgeS002G035082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P04AtanDown ^ 2) 4 1 q11EdgeS002G035082P04AtanH5 q11EdgeS002G035082P04AtanH4 q11EdgeS002G035082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_41c6d7279fbca287 : q11EdgeS002G035082P04AtanH3 = N3.frac (8937402290011885471899186224197550195254706543839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanH3_exact : hsum (-q11EdgeS002G035082P04AtanDown ^ 2) 3 3 = q11EdgeS002G035082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge8 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (-4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P04AtanH3 = N3.frac (8937402290011885471899186224197550195254706543839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_41c6d7279fbca287
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P04AtanH4 = N3.frac (3283177022782199794322759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21fbe2a00e79afdf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4596553462003381791025 : Int) * (3283177022782199794322759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-15091298710439476355159096890635855552339437975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH4) = N3.frac (-15091298710439476355159096890635855552339437975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-15091298710439476355159096890635855552339437975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8937402290011885471899186224197550195254706543839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH4)) = N3.frac (8937402290011885471899186224197550195254706543839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8937402290011885471899186224197550195254706543839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8937402290011885471899186224197550195254706543839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH4)) = q11EdgeS002G035082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P04AtanDown ^ 2) 3 2 q11EdgeS002G035082P04AtanH4 q11EdgeS002G035082P04AtanH3 q11EdgeS002G035082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bfcb8ab2ff3ece06 : q11EdgeS002G035082P04AtanH2 = N3.frac (18926234636116087395699858826255663783796501109611538982986532330875423637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanH2_exact : hsum (-q11EdgeS002G035082P04AtanDown ^ 2) 2 4 = q11EdgeS002G035082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge8 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (-4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P04AtanH2 = N3.frac (18926234636116087395699858826255663783796501109611538982986532330875423637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bfcb8ab2ff3ece06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P04AtanH3 = N3.frac (8937402290011885471899186224197550195254706543839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_41c6d7279fbca287
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4596553462003381791025 : Int) * (8937402290011885471899186224197550195254706543839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-41081247437471084613856884795250154079594592248954509584796963499244975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH3) = N3.frac (-41081247437471084613856884795250154079594592248954509584796963499244975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-41081247437471084613856884795250154079594592248954509584796963499244975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18926234636116087395699858826255663783796501109611538982986532330875423637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH3)) = N3.frac (18926234636116087395699858826255663783796501109611538982986532330875423637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18926234636116087395699858826255663783796501109611538982986532330875423637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18926234636116087395699858826255663783796501109611538982986532330875423637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH3)) = q11EdgeS002G035082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P04AtanDown ^ 2) 2 3 q11EdgeS002G035082P04AtanH3 q11EdgeS002G035082P04AtanH2 q11EdgeS002G035082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ee12d407057dd89 : q11EdgeS002G035082P04AtanH1 = N3.frac (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanH1_exact : hsum (-q11EdgeS002G035082P04AtanDown ^ 2) 1 5 = q11EdgeS002G035082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge8 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (-4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P04AtanH1 = N3.frac (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2ee12d407057dd89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P04AtanH2 = N3.frac (18926234636116087395699858826255663783796501109611538982986532330875423637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bfcb8ab2ff3ece06
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4596553462003381791025 : Int) * (18926234636116087395699858826255663783796501109611538982986532330875423637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-17399089867865543264605642305189924253738045023402244307054718225725891898420281626409735891585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH2) = N3.frac (-17399089867865543264605642305189924253738045023402244307054718225725891898420281626409735891585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-17399089867865543264605642305189924253738045023402244307054718225725891898420281626409735891585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH2)) = N3.frac (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH2)) = q11EdgeS002G035082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P04AtanDown ^ 2) 1 4 q11EdgeS002G035082P04AtanH2 q11EdgeS002G035082P04AtanH1 q11EdgeS002G035082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8464d70e074a7f64 : q11EdgeS002G035082P04AtanH0 = N3.frac (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanH0_exact : hsum (-q11EdgeS002G035082P04AtanDown ^ 2) 0 6 = q11EdgeS002G035082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge8 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (-4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P04AtanH0 = N3.frac (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8464d70e074a7f64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P04AtanH1 = N3.frac (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2ee12d407057dd89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4596553462003381791025 : Int) * (1909995462076393163896527225371241866657296113821858653574846107582605188786454589683372459742591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-8779396253617993911493156301823472667222365437584776336112607691969526330227920461588451626438223576476131668054045775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH1) = N3.frac (-8779396253617993911493156301823472667222365437584776336112607691969526330227920461588451626438223576476131668054045775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-8779396253617993911493156301823472667222365437584776336112607691969526330227920461588451626438223576476131668054045775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH1)) = N3.frac (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P04AtanDown ^ 2)) * q11EdgeS002G035082P04AtanH1)) = q11EdgeS002G035082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P04AtanDown ^ 2) 0 5 q11EdgeS002G035082P04AtanH1 q11EdgeS002G035082P04AtanH0 q11EdgeS002G035082P04AtanH1_exact hBridge33
theorem q11EdgeS002G035082P04AtanP0_exact : (q11EdgeS002G035082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_661689f07be97d9b : q11EdgeS002G035082P04AtanP1 = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanP1_exact : (q11EdgeS002G035082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P04AtanP1 = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_661689f07be97d9b
  have hBridge2 : q11EdgeS002G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge10 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4596553462003381791025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04AtanP0 * (q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4596553462003381791025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4596553462003381791025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P04AtanP0 * (q11EdgeS002G035082P04AtanDown ^ 2)) = q11EdgeS002G035082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04AtanDown ^ 2) 0 q11EdgeS002G035082P04AtanP0 q11EdgeS002G035082P04AtanP1 q11EdgeS002G035082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_65090045ac94b7ba : q11EdgeS002G035082P04AtanP2 = N3.frac (21128303729055274610487459993610536770550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanP2_exact : (q11EdgeS002G035082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P04AtanP2 = N3.frac (21128303729055274610487459993610536770550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65090045ac94b7ba
  have hBridge2 : q11EdgeS002G035082P04AtanP1 = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_661689f07be97d9b
  have hBridge3 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge10 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4596553462003381791025 : Int) * (4596553462003381791025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (21128303729055274610487459993610536770550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04AtanP1 * (q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (21128303729055274610487459993610536770550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21128303729055274610487459993610536770550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (21128303729055274610487459993610536770550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P04AtanP1 * (q11EdgeS002G035082P04AtanDown ^ 2)) = q11EdgeS002G035082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04AtanDown ^ 2) 1 q11EdgeS002G035082P04AtanP1 q11EdgeS002G035082P04AtanP2 q11EdgeS002G035082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6adb2692c991f6f0 : q11EdgeS002G035082P04AtanP3 = N3.frac (97117377652047984008121228900623667535434213660609830587933140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanP3_exact : (q11EdgeS002G035082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P04AtanP3 = N3.frac (97117377652047984008121228900623667535434213660609830587933140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6adb2692c991f6f0
  have hBridge2 : q11EdgeS002G035082P04AtanP2 = N3.frac (21128303729055274610487459993610536770550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65090045ac94b7ba
  have hBridge3 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge10 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21128303729055274610487459993610536770550625 : Int) * (4596553462003381791025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (97117377652047984008121228900623667535434213660609830587933140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04AtanP2 * (q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (97117377652047984008121228900623667535434213660609830587933140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97117377652047984008121228900623667535434213660609830587933140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (97117377652047984008121228900623667535434213660609830587933140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P04AtanP2 * (q11EdgeS002G035082P04AtanDown ^ 2)) = q11EdgeS002G035082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04AtanDown ^ 2) 2 q11EdgeS002G035082P04AtanP2 q11EdgeS002G035082P04AtanP3 q11EdgeS002G035082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa376395751cad53 : q11EdgeS002G035082P04AtanP4 = N3.frac (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanP4_exact : (q11EdgeS002G035082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P04AtanP4 = N3.frac (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa376395751cad53
  have hBridge2 : q11EdgeS002G035082P04AtanP3 = N3.frac (97117377652047984008121228900623667535434213660609830587933140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6adb2692c991f6f0
  have hBridge3 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge10 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97117377652047984008121228900623667535434213660609830587933140625 : Int) * (4596553462003381791025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04AtanP3 * (q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P04AtanP3 * (q11EdgeS002G035082P04AtanDown ^ 2)) = q11EdgeS002G035082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04AtanDown ^ 2) 3 q11EdgeS002G035082P04AtanP3 q11EdgeS002G035082P04AtanP4 q11EdgeS002G035082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd78047658e27cec : q11EdgeS002G035082P04AtanP5 = N3.frac (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanP5_exact : (q11EdgeS002G035082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P04AtanP5 = N3.frac (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd78047658e27cec
  have hBridge2 : q11EdgeS002G035082P04AtanP4 = N3.frac (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa376395751cad53
  have hBridge3 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge10 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446405218467211022958765502264044180868145242210697725113432955685485636518265687890625 : Int) * (4596553462003381791025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04AtanP4 * (q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P04AtanP4 * (q11EdgeS002G035082P04AtanDown ^ 2)) = q11EdgeS002G035082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04AtanDown ^ 2) 4 q11EdgeS002G035082P04AtanP4 q11EdgeS002G035082P04AtanP5 q11EdgeS002G035082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_853fde6841d22c50 : q11EdgeS002G035082P04AtanP6 = N3.frac (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanP6_exact : (q11EdgeS002G035082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P04AtanP6 = N3.frac (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_853fde6841d22c50
  have hBridge2 : q11EdgeS002G035082P04AtanP5 = N3.frac (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd78047658e27cec
  have hBridge3 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67797886855 : Int) * (67797886855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4596553462003381791025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P04AtanDown ^ 2) = (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanDown) := pow_two q11EdgeS002G035082P04AtanDown
  have hBridge10 : (q11EdgeS002G035082P04AtanDown ^ 2) = N3.frac (4596553462003381791025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051925452401834810227000631172184139811063340393474532094179183886788110365784171957807704245623966806640625 : Int) * (4596553462003381791025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P04AtanP5 * (q11EdgeS002G035082P04AtanDown ^ 2)) = N3.frac (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P04AtanP5 * (q11EdgeS002G035082P04AtanDown ^ 2)) = q11EdgeS002G035082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P04AtanDown ^ 2) 5 q11EdgeS002G035082P04AtanP5 q11EdgeS002G035082P04AtanP6 q11EdgeS002G035082P04AtanP5_exact hBridge19
def q11EdgeS002G035082P04AtanSeries : QI := ⟨((463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Rat) / (9009 * 2 ^ 507)), ((463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G035082P04AtanShifted : QI := ⟨((463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Rat) / (9009 * 2 ^ 507)), ((463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G035082P04AtanPositive : QI := ⟨((521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G035082P04AtanValue : QI := ⟨((1592194259717 : Rat) / 1099511627776), ((1592194259719 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_907d6e44e37d89d5 : q11EdgeS002G035082P04AtanSeries.lo = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ad4d73b51bc5728 : q11EdgeS002G035082P04AtanSeries.hi = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanSeries_exact : atser q11EdgeS002G035082P04AtanRatio = q11EdgeS002G035082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P04AtanRatio q11EdgeS002G035082P04AtanDown q11EdgeS002G035082P04AtanUp q11EdgeS002G035082P04AtanH0 q11EdgeS002G035082P04AtanP6 q11EdgeS002G035082P04AtanSeries
    q11EdgeS002G035082P04AtanDown_exact q11EdgeS002G035082P04AtanUp_exact q11EdgeS002G035082P04AtanH0_exact q11EdgeS002G035082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P04AtanDown = N3.frac (67797886855) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082P04AtanUp = N3.frac (135595773711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P04AtanH0 = N3.frac (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8464d70e074a7f64
  have hBridge7 : q11EdgeS002G035082P04AtanP6 = N3.frac (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_853fde6841d22c50
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (67797886855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67797886855 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (67797886855 : Int) * (1738778382568869948111506830219746086815674230686098714280730101373136725679216364575857085310217554924579432958033857457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (117885500047324148987273660998798039980758088732595289652165912119688603864044684110578388734512212364211384454148837431128884027735 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanH0) = N3.frac (117885500047324148987273660998798039980758088732595289652165912119688603864044684110578388734512212364211384454148837431128884027735) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67797886855 : Int) * (9431785042010509195179934346745446374897202650740570201906578609884352674381093486605176039260308913748130754960065345176025390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (639455095118909924135746300206976110811750457570915260507046721873102527252606033356035183167127461626643722892528240315650689492200927734375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanP6) = N3.frac (639455095118909924135746300206976110811750457570915260507046721873102527252606033356035183167127461626643722892528240315650689492200927734375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (639455095118909924135746300206976110811750457570915260507046721873102527252606033356035183167127461626643722892528240315650689492200927734375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (639455095118909924135746300206976110811750457570915260507046721873102527252606033356035183167127461626643722892528240315650689492200927734375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanP6) / (13 : Rat)) = N3.frac (639455095118909924135746300206976110811750457570915260507046721873102527252606033356035183167127461626643722892528240315650689492200927734375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((117885500047324148987273660998798039980758088732595289652165912119688603864044684110578388734512212364211384454148837431128884027735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (639455095118909924135746300206976110811750457570915260507046721873102527252606033356035183167127461626643722892528240315650689492200927734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanH0) - ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanP6) / (13 : Rat))) = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((117885500047324148987273660998798039980758088732595289652165912119688603864044684110578388734512212364211384454148837431128884027735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (639455095118909924135746300206976110811750457570915260507046721873102527252606033356035183167127461626643722892528240315650689492200927734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (463173180487966340205613424799842383581248475787015153938732185611454993308093419705475856818851869924131725131323316645389542496197916317842982824114243795 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanH0) + ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanP6) / (13 : Rat))) = N3.frac (463173180487966340205613424799842383581248475787015153938732185611454993308093419705475856818851869924131725131323316645389542496197916317842982824114243795) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((135595773711 : Int) * 549755813888 - (67797886855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G035082P04AtanUp - q11EdgeS002G035082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((463173180487966340205613424799842383581248475787015153938732185611454993308093419705475856818851869924131725131323316645389542496197916317842982824114243795 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanH0) + ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P04AtanUp - q11EdgeS002G035082P04AtanDown)) = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082P04AtanSeries.lo = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_907d6e44e37d89d5
  have hBridge52 : q11EdgeS002G035082P04AtanSeries.hi = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ad4d73b51bc5728
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanH0) - ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanP6) / (13 : Rat))) = q11EdgeS002G035082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanH0) + ((q11EdgeS002G035082P04AtanDown * q11EdgeS002G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P04AtanUp - q11EdgeS002G035082P04AtanDown)) = q11EdgeS002G035082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22541bedce39d4ef : q11EdgeS002G035082P04AtanShifted.lo = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17828f551e3d67a4 : q11EdgeS002G035082P04AtanShifted.hi = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanShifted_exact : atanS q11EdgeS002G035082P04AtanReduced = q11EdgeS002G035082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P04AtanReduced q11EdgeS002G035082P04AtanRatio q11EdgeS002G035082P04AtanIndex q11EdgeS002G035082P04AtanSeries q11EdgeS002G035082P04AtanShifted
    q11EdgeS002G035082P04AtanIndex_exact q11EdgeS002G035082P04AtanRatio_exact q11EdgeS002G035082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P04AtanSeries.lo = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_907d6e44e37d89d5
  have hBridge5 : q11EdgeS002G035082P04AtanSeries.hi = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ad4d73b51bc5728
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082P04AtanSeries.lo) = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082P04AtanSeries.hi) = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082P04AtanShifted.lo = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22541bedce39d4ef
  have hBridge17 : q11EdgeS002G035082P04AtanShifted.hi = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17828f551e3d67a4
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082P04AtanSeries.lo) = q11EdgeS002G035082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082P04AtanSeries.hi) = q11EdgeS002G035082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3015118d12192bea : q11EdgeS002G035082P04AtanPositive.lo = N3.frac (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c650bc9ac4889925 : q11EdgeS002G035082P04AtanPositive.hi = N3.frac (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P04AtanPositive_exact : atanP q11EdgeS002G035082P04AtanMagnitude = q11EdgeS002G035082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P04AtanMagnitude q11EdgeS002G035082P04AtanReduced q11EdgeS002G035082P04AtanShifted q11EdgeS002G035082P04AtanPositive
    q11EdgeS002G035082P04AtanReduced_exact q11EdgeS002G035082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P04AtanMagnitude = N3.frac (8246491759544250479051) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (1 : Int) * 1016987362650000000000 < (8246491759544250479051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7229504396894250479050 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P04AtanShifted.lo = N3.frac (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22541bedce39d4ef
  have hBridge24 : q11EdgeS002G035082P04AtanShifted.hi = N3.frac (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17828f551e3d67a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (463173180491399425250754632565042189421483660753871736051435887405655450467427522976353208927209271984983653740720152683289048388002736973713918879085480147 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P04AtanShifted.hi) = N3.frac (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (463173180487080055443778615644990239209161606897430067804538897060392226551577299602703744856620405160262086469508788445460498355120424462206792338274400045 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P04AtanShifted.lo) = N3.frac (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P04AtanPositive.lo = N3.frac (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3015118d12192bea
  have hBridge46 : q11EdgeS002G035082P04AtanPositive.hi = N3.frac (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c650bc9ac4889925
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P04AtanShifted.hi) = q11EdgeS002G035082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P04AtanShifted.lo) = q11EdgeS002G035082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P04AtanValue_exact : atanI q11EdgeS002G035082P04AtanArgument = q11EdgeS002G035082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P04AtanArgument q11EdgeS002G035082P04AtanMagnitude q11EdgeS002G035082P04AtanPositive q11EdgeS002G035082P04AtanValue
    q11EdgeS002G035082P04AtanMagnitude_exact q11EdgeS002G035082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P04AtanArgument = N3.frac (8246491759544250479051) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (0 : Int) * 1016987362650000000000 ≤ (8246491759544250479051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8246491759544250479051 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P04AtanPositive.lo = N3.frac (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3015118d12192bea
  have hBridge10 : q11EdgeS002G035082P04AtanPositive.hi = N3.frac (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c650bc9ac4889925
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1592194259717 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39737190381363845724248638401355675610080680116467008913986494897810028540667682985893576601974443270377354661546902768922133500533465055002694226504785742201263275114496 rfl
  have hInt13 : (521291570853661326296074422470903379016156305276174684788497580358746961689363107689995757454296292304573594447587036083767855717629306740808930086845392756818021721976221 : Int) * 1099511627776 < ((1592194259717 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 320247868048034861635966522471689255570580064424572672341567361732781638595681353451403545734012746082312319866104326231591028904518799422749218676970414257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P04AtanPositive.lo) = N3.frac (1592194259717) 1099511627776 := root129_rdn_cert (1592194259717 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1592194259719 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 132670885402972318003806065624593956452214495761424146293618896209385825550786563532119084180219939902469837583721440714796577103896696219465006037944127210190240871350271 rfl
  have hInt17 : (521291570854073253502671712657922270270654720506241209898244667492980101219207525778161367621661088293255896029803334129018066140217429420188319947943976385076837438837347 : Int) * 1099511627776 ≤ (1592194259719 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227314173026426389356409095248450974728446248779615534961934960421205841585562472905178038155767249450219836943929788285716585301155568258286906865531072789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G035082P04AtanPositive.hi) = N3.frac (1592194259719) 1099511627776 := root129_rup_cert (1592194259719 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P04AtanValue.lo = N3.frac (1592194259717) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082P04AtanValue.hi = N3.frac (1592194259719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592194259717 : Int) * 1099511627776 = (1592194259717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P04AtanPositive.lo) = q11EdgeS002G035082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592194259719 : Int) * 1099511627776 = (1592194259719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P04AtanPositive.hi) = q11EdgeS002G035082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P04 : EV := ⟨⟨((-289115300115 : Rat) / 549755813888), ((-578230598575 : Rat) / 1099511627776)⟩, ⟨((1099597515503 : Rat) / 2199023255552), ((274899379381 : Rat) / 549755813888)⟩, ⟨((1592194259717 : Rat) / 1099511627776), ((1592194259719 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082P04AtU_exact : edge q11EdgeS002G035082P04U q11EdgeS002G035082Y = q11EdgeS002G035082P04 := by
  refine q11Edge082_exact q11EdgeS002G035082P04U q11EdgeS002G035082Y q11EdgeS002G035082P04LogArgument q11EdgeS002G035082P04AtanArgument q11EdgeS002G035082P04LogValue q11EdgeS002G035082P04AtanValue q11EdgeS002G035082P04
    q11EdgeS002G035082P04LogArgument_exact q11EdgeS002G035082P04AtanArgument_exact q11EdgeS002G035082P04LogValue_exact q11EdgeS002G035082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P04U = N3.frac (8246491759544250479051) (5039444834987502245000) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (5039444834987502245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039444834987502244999 rfl
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (8246491759544250479051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8246491759544250479051 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P04LogValue.lo = N3.frac (1099597515503) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082P04LogValue.hi = N3.frac (274899379381) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1099597515503 : Int) * (2199023255552 : Int) = (1099597515503 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.lo) = N3.frac (1099597515503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (274899379381 : Int) * (549755813888 : Int) = (274899379381 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.hi) = N3.frac (274899379381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P04AtanValue.lo = N3.frac (1592194259717) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082P04AtanValue.hi = N3.frac (1592194259719) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1099597515503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1099425740049 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1099425740049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8246491759544250479051 : Int) * (-1099425740049 : Int) * (11081856387208928620032808714240000 : Int) = (-9066405305544917741893668446213499 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9066405305544917741893668446213499) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1592194259717 : Int) * (8657700302506975484400631808 : Int) = (2530064751587595258390703125 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.lo) = N3.frac (2530064751587595258390703125) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9066405305544917741893668446213499 : Int) * 8657700302506975484400631808 + (2530064751587595258390703125 : Int) * 11081856387208928620032808714240000) * (11081856387208928620032808714240000 : Int) = (-5827922423512795811153568446213499 : Int) * 11081856387208928620032808714240000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.lo)) = N3.frac (-5827922423512795811153568446213499) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((274899379381 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-274856434507 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.hi) - (1 : Rat)) = N3.frac (-274856434507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8246491759544250479051 : Int) * (-274856434507 : Int) * (2770464096802232155008202178560000 : Int) = (-2266601322219689473963684557012857 : Int) * 5039444834987502245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2266601322219689473963684557012857) (2770464096802232155008202178560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1592194259719 : Int) * (8657700302506975484400631808 : Int) = (2530064751590773343898984375 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.hi) = N3.frac (2530064751590773343898984375) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2770464096802232155008202178560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2266601322219689473963684557012857 : Int) * 8657700302506975484400631808 + (2530064751590773343898984375 : Int) * 2770464096802232155008202178560000) * (2770464096802232155008202178560000 : Int) = (-1456980601710642003916009557012857 : Int) * 2770464096802232155008202178560000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.hi)) = N3.frac (-1456980601710642003916009557012857) (2770464096802232155008202178560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11081856387208928620032808714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-578230600230 : Int) * 11081856387208928620032808714240000 ≤ (-5827922423512795811153568446213499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9673112090622246520534359160651776 rfl
  have hInt80 : (-5827922423512795811153568446213499 : Int) * 1099511627776 < ((-578230600230 : Int)+1) * 11081856387208928620032808714240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408744296586682099498449553588223 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.lo))) = N3.frac (-578230600230) 1099511627776 := root129_rdn_cert (-578230600230 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2770464096802232155008202178560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-578230598575 : Int)-1) * 2770464096802232155008202178560000 < (-1456980601710642003916009557012857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2347986615616927480796957500243967 rfl
  have hInt84 : (-1456980601710642003916009557012857 : Int) * 1099511627776 ≤ (-578230598575 : Int) * 2770464096802232155008202178560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422477481185304674211244678316032 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.hi))) = N3.frac (-578230598575) 1099511627776 := root129_rup_cert (-578230598575 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P04.g.lo = N3.frac (-289115300115) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-578230600230 : Int) * 549755813888 = (-289115300115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.lo))) = q11EdgeS002G035082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P04.g.hi = N3.frac (-578230598575) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-578230598575 : Int) * 1099511627776 = (-578230598575 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P04AtanValue.hi))) = q11EdgeS002G035082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P04.l.lo = N3.frac (1099597515503) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1099597515503 : Int) * 2199023255552 = (1099597515503 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.lo) = q11EdgeS002G035082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P04.l.hi = N3.frac (274899379381) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (274899379381 : Int) * 549755813888 = (274899379381 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P04LogValue.hi) = q11EdgeS002G035082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P04.a.lo = N3.frac (1592194259717) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1592194259717 : Int) * 1099511627776 = (1592194259717 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082P04AtanValue.lo = q11EdgeS002G035082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P04.a.hi = N3.frac (1592194259719) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1592194259719 : Int) * 1099511627776 = (1592194259719 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082P04AtanValue.hi = q11EdgeS002G035082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P04_exact : edge (q11EdgeS002G035082X - pinnedEdge 4) q11EdgeS002G035082Y = q11EdgeS002G035082P04 := by
  rw [q11EdgeS002G035082P04U_exact]
  exact q11EdgeS002G035082P04AtU_exact

end Li2Lean.P0.Q11Data
end
