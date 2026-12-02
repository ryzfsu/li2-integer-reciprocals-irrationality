/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P04U : Rat := ((8254066289475653663339 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082P04LogArgument : Rat := ((68943247121548968594340336565389810752628921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082P04AtanArgument : Rat := ((8254066289475653663339 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082P04U_exact : q11EdgeS002G022082X - pinnedEdge 4 = q11EdgeS002G022082P04U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (24 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (8254066289475653663339 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 4) = N3.frac (8254066289475653663339) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P04U = N3.frac (8254066289475653663339) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8254066289475653663339 : Int) * 5031030560458060805000 = (8254066289475653663339 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 4) = q11EdgeS002G022082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P04LogArgument_exact : q11EdgeS002G022082P04U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P04LogArgument := by
  have hBridge1 : q11EdgeS002G022082P04U = N3.frac (8254066289475653663339) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8254066289475653663339 : Int) * (8254066289475653663339 : Int) * (25311268500262949416796221301077248025000000 : Int) = (68129610311058385256837836565389810752628921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082P04U * q11EdgeS002G022082P04U) = N3.frac (68129610311058385256837836565389810752628921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04U ^ 2) = (q11EdgeS002G022082P04U * q11EdgeS002G022082P04U) := pow_two q11EdgeS002G022082P04U
  have hBridge8 : (q11EdgeS002G022082P04U ^ 2) = N3.frac (68129610311058385256837836565389810752628921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68129610311058385256837836565389810752628921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (68943247121548968594340336565389810752628921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P04U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (68943247121548968594340336565389810752628921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P04LogArgument = N3.frac (68943247121548968594340336565389810752628921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68943247121548968594340336565389810752628921 : Int) * 25311268500262949416796221301077248025000000 = (68943247121548968594340336565389810752628921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082P04U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P04AtanArgument_exact : q11EdgeS002G022082P04U / q11EdgeS002G022082Y = q11EdgeS002G022082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P04U = N3.frac (8254066289475653663339) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8254066289475653663339 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (8254066289475653663339 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P04U / q11EdgeS002G022082Y) = N3.frac (8254066289475653663339) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P04AtanArgument = N3.frac (8254066289475653663339) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8254066289475653663339 : Int) * 902018187450000000000 = (8254066289475653663339 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P04U / q11EdgeS002G022082Y) = q11EdgeS002G022082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P04LogK : Int := 2
def q11EdgeS002G022082P04LogDown : Rat := ((374358469361 : Rat) / 549755813888)
def q11EdgeS002G022082P04LogUp : Rat := ((748716938723 : Rat) / 1099511627776)
def q11EdgeS002G022082P04LogY : Rat := ((-175397344527 : Rat) / 924114283249)
theorem q11EdgeS002G022082P04LogK_exact : logRed q11EdgeS002G022082P04LogArgument = q11EdgeS002G022082P04LogK := by
  have hBridge1 : q11EdgeS002G022082P04LogArgument = N3.frac (68943247121548968594340336565389810752628921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6815112865563963661281327775482685403790519 : Int) * 68943247121548968594340336565389810752628921 + (18563115888361854332401258099871740798082305 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P04LogArgument.num = (68943247121548968594340336565389810752628921 : Int) ∧ q11EdgeS002G022082P04LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (-6815112865563963661281327775482685403790519) (18563115888361854332401258099871740798082305) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68943247121548968594340336565389810752628921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68943247121548968594340336565389810752628921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68943247121548968594340336565389810752628921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50622537000525898833592442602154496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68943247121548968594340336565389810752628921 : Int) * 1 * (50622537000525898833592442602154496050000000 : Int) = (68943247121548968594340336565389810752628921 : Int) * 25311268500262949416796221301077248025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P04LogArgument / pow2z (1 : Int)) = N3.frac (68943247121548968594340336565389810752628921) (50622537000525898833592442602154496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50622537000525898833592442602154496050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50622537000525898833592442602154496049999999 rfl
  have hInt41 : (4 : Int) * 50622537000525898833592442602154496050000000 < (68943247121548968594340336565389810752628921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4339593362543310448651239287551448057886762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G022082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68943247121548968594340336565389810752628921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G022082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G022082P04LogDown_exact : rdn (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK) = q11EdgeS002G022082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogArgument = N3.frac (68943247121548968594340336565389810752628921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68943247121548968594340336565389810752628921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (68943247121548968594340336565389810752628921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK) = N3.frac (68943247121548968594340336565389810752628921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101245074001051797667184885204308992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748716938722 : Int) * 101245074001051797667184885204308992100000000 ≤ (68943247121548968594340336565389810752628921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27478828127437832188223796098330503804509696 rfl
  have hInt18 : (68943247121548968594340336565389810752628921 : Int) * 1099511627776 < ((748716938722 : Int)+1) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73766245873613965478961089105978488295490303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK)) = N3.frac (748716938722) 1099511627776 := root129_rdn_cert (748716938722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P04LogDown = N3.frac (374358469361) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748716938722 : Int) * 549755813888 = (374358469361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK)) = q11EdgeS002G022082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P04LogUp_exact : rup (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK) = q11EdgeS002G022082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogArgument = N3.frac (68943247121548968594340336565389810752628921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68943247121548968594340336565389810752628921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (68943247121548968594340336565389810752628921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK) = N3.frac (68943247121548968594340336565389810752628921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101245074001051797667184885204308992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748716938723 : Int)-1) * 101245074001051797667184885204308992100000000 < (68943247121548968594340336565389810752628921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27478828127437832188223796098330503804509695 rfl
  have hInt18 : (68943247121548968594340336565389810752628921 : Int) * 1099511627776 ≤ (748716938723 : Int) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73766245873613965478961089105978488295490304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK)) = N3.frac (748716938723) 1099511627776 := root129_rup_cert (748716938723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P04LogUp = N3.frac (748716938723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748716938723 : Int) * 1099511627776 = (748716938723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P04LogArgument / pow2z q11EdgeS002G022082P04LogK)) = q11EdgeS002G022082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P04LogY_exact : logCoordinate q11EdgeS002G022082P04LogDown = q11EdgeS002G022082P04LogY := by
  have hBridge1 : q11EdgeS002G022082P04LogDown = N3.frac (374358469361) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374358469361 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175397344527 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P04LogDown - (1 : Rat)) = N3.frac (-175397344527) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374358469361 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924114283249 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P04LogDown + (1 : Rat)) = N3.frac (924114283249) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175397344527 : Int) * 549755813888 * (924114283249 : Int) = (-175397344527 : Int) * 549755813888 * (924114283249 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P04LogDown - (1 : Rat)) / (q11EdgeS002G022082P04LogDown + (1 : Rat))) = N3.frac (-175397344527) (924114283249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P04LogDown = ((q11EdgeS002G022082P04LogDown - (1 : Rat)) / (q11EdgeS002G022082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P04LogDown = N3.frac (-175397344527) (924114283249) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt23 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175397344527 : Int) * 924114283249 = (-175397344527 : Int) * 924114283249 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P04LogDown = q11EdgeS002G022082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P04LogH0 : Rat := ((177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972 : Rat) / 174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385)
def q11EdgeS002G022082P04LogH1 : Rat := ((209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809 : Rat) / 614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155)
def q11EdgeS002G022082P04LogH2 : Rat := ((49225790038585344553868117960278019570711905808535324892056934657685037152 : Rat) / 239781032757761480970413460014632973021812710270971887838212475915785380385)
def q11EdgeS002G022082P04LogH3 : Rat := ((8253634498845413394162212700674048191531747817335 : Rat) / 56155649726317907652668536315686549239971539384077)
def q11EdgeS002G022082P04LogH4 : Rat := ((9670737349757051253639572 : Rat) / 84544733641976487197604099)
def q11EdgeS002G022082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P04LogP1 : Rat := ((30764228467123136853729 : Rat) / 853987208504813001996001)
def q11EdgeS002G022082P04LogP2 : Rat := ((946437753177349590690668196491632277141205441 : Rat) / 729294152289842956528162809294630509610019992001)
def q11EdgeS002G022082P04LogP3 : Rat := ((29116427268658679344713255423304198057520168161390280751667155939489 : Rat) / 622807877292886963559515480557488241615097948755771137242110327053988001)
def q11EdgeS002G022082P04LogP4 : Rat := ((895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481 : Rat) / 531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001)
def q11EdgeS002G022082P04LogP5 : Rat := ((27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649 : Rat) / 454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001)
def q11EdgeS002G022082P04LogP6 : Rat := ((847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121 : Rat) / 387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001)
theorem q11EdgeS002G022082P04LogH6_exact : hsum (q11EdgeS002G022082P04LogY ^ 2) 6 0 = q11EdgeS002G022082P04LogH6 := by
  have hBridge1 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt2 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge6 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge8 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P04LogH5_exact : hsum (q11EdgeS002G022082P04LogY ^ 2) 5 1 = q11EdgeS002G022082P04LogH5 := by
  have hBridge1 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt2 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge6 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge8 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30764228467123136853729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 853987208504813001996001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH6)) = q11EdgeS002G022082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 5 0 q11EdgeS002G022082P04LogH6 q11EdgeS002G022082P04LogH5 q11EdgeS002G022082P04LogH6_exact hBridge32
theorem q11EdgeS002G022082P04LogH4_exact : hsum (q11EdgeS002G022082P04LogY ^ 2) 4 2 = q11EdgeS002G022082P04LogH4 := by
  have hBridge1 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt2 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge6 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge8 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogH4 = N3.frac (9670737349757051253639572) (84544733641976487197604099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9393859293552943021956011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30764228467123136853729 : Int) * (1 : Int) * (9393859293552943021956011 : Int) = (30764228467123136853729 : Int) * 853987208504813001996001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH5) = N3.frac (30764228467123136853729) (9393859293552943021956011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9393859293552943021956011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84544733641976487197604099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9393859293552943021956011 + (30764228467123136853729 : Int) * 9) * (84544733641976487197604099 : Int) = (9670737349757051253639572 : Int) * 9 * 9393859293552943021956011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH5)) = N3.frac (9670737349757051253639572) (84544733641976487197604099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84544733641976487197604099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84544733641976487197604099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9670737349757051253639572 : Int) * 84544733641976487197604099 = (9670737349757051253639572 : Int) * 84544733641976487197604099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH5)) = q11EdgeS002G022082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 4 1 q11EdgeS002G022082P04LogH5 q11EdgeS002G022082P04LogH4 q11EdgeS002G022082P04LogH5_exact hBridge32
theorem q11EdgeS002G022082P04LogH3_exact : hsum (q11EdgeS002G022082P04LogY ^ 2) 3 3 = q11EdgeS002G022082P04LogH3 := by
  have hBridge1 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt2 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge6 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge8 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogH3 = N3.frac (8253634498845413394162212700674048191531747817335) (56155649726317907652668536315686549239971539384077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P04LogH4 = N3.frac (9670737349757051253639572) (84544733641976487197604099) := rfl
  have hInt19 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84544733641976487197604099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8022235675188272521809790902240935605710219912011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30764228467123136853729 : Int) * (9670737349757051253639572 : Int) * (8022235675188272521809790902240935605710219912011 : Int) = (33056974808162981764631685490444655117361129332 : Int) * 853987208504813001996001 * 84544733641976487197604099 := rfl
  have hBridge23 : ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH4) = N3.frac (33056974808162981764631685490444655117361129332) (8022235675188272521809790902240935605710219912011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8022235675188272521809790902240935605710219912011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56155649726317907652668536315686549239971539384077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8022235675188272521809790902240935605710219912011 + (33056974808162981764631685490444655117361129332 : Int) * 7) * (56155649726317907652668536315686549239971539384077 : Int) = (8253634498845413394162212700674048191531747817335 : Int) * 7 * 8022235675188272521809790902240935605710219912011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH4)) = N3.frac (8253634498845413394162212700674048191531747817335) (56155649726317907652668536315686549239971539384077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56155649726317907652668536315686549239971539384077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56155649726317907652668536315686549239971539384077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8253634498845413394162212700674048191531747817335 : Int) * 56155649726317907652668536315686549239971539384077 = (8253634498845413394162212700674048191531747817335 : Int) * 56155649726317907652668536315686549239971539384077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH4)) = q11EdgeS002G022082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 3 2 q11EdgeS002G022082P04LogH4 q11EdgeS002G022082P04LogH3 q11EdgeS002G022082P04LogH4_exact hBridge32
theorem q11EdgeS002G022082P04LogH2_exact : hsum (q11EdgeS002G022082P04LogY ^ 2) 2 4 = q11EdgeS002G022082P04LogH2 := by
  have hBridge1 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt2 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge6 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge8 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogH2 = N3.frac (49225790038585344553868117960278019570711905808535324892056934657685037152) (239781032757761480970413460014632973021812710270971887838212475915785380385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P04LogH3 = N3.frac (8253634498845413394162212700674048191531747817335) (56155649726317907652668536315686549239971539384077) := rfl
  have hInt19 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56155649726317907652668536315686549239971539384077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47956206551552296194082692002926594604362542054194377567642495183157076077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30764228467123136853729 : Int) * (8253634498845413394162212700674048191531747817335 : Int) * (47956206551552296194082692002926594604362542054194377567642495183157076077 : Int) = (253916697406609671957085191470284993269872750868189464882887894905592215 : Int) * 853987208504813001996001 * 56155649726317907652668536315686549239971539384077 := rfl
  have hBridge23 : ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH3) = N3.frac (253916697406609671957085191470284993269872750868189464882887894905592215) (47956206551552296194082692002926594604362542054194377567642495183157076077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47956206551552296194082692002926594604362542054194377567642495183157076077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239781032757761480970413460014632973021812710270971887838212475915785380385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47956206551552296194082692002926594604362542054194377567642495183157076077 + (253916697406609671957085191470284993269872750868189464882887894905592215 : Int) * 5) * (239781032757761480970413460014632973021812710270971887838212475915785380385 : Int) = (49225790038585344553868117960278019570711905808535324892056934657685037152 : Int) * 5 * 47956206551552296194082692002926594604362542054194377567642495183157076077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH3)) = N3.frac (49225790038585344553868117960278019570711905808535324892056934657685037152) (239781032757761480970413460014632973021812710270971887838212475915785380385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239781032757761480970413460014632973021812710270971887838212475915785380385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239781032757761480970413460014632973021812710270971887838212475915785380385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49225790038585344553868117960278019570711905808535324892056934657685037152 : Int) * 239781032757761480970413460014632973021812710270971887838212475915785380385 = (49225790038585344553868117960278019570711905808535324892056934657685037152 : Int) * 239781032757761480970413460014632973021812710270971887838212475915785380385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH3)) = q11EdgeS002G022082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 2 3 q11EdgeS002G022082P04LogH3 q11EdgeS002G022082P04LogH2 q11EdgeS002G022082P04LogH3_exact hBridge32
theorem q11EdgeS002G022082P04LogH1_exact : hsum (q11EdgeS002G022082P04LogY ^ 2) 1 5 = q11EdgeS002G022082P04LogH1 := by
  have hBridge1 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt2 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge6 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge8 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogH1 = N3.frac (209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809) (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P04LogH2 = N3.frac (49225790038585344553868117960278019570711905808535324892056934657685037152) (239781032757761480970413460014632973021812710270971887838212475915785380385) := rfl
  have hInt19 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239781032757761480970413460014632973021812710270971887838212475915785380385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204769934817201850432015548982158055544430311155947974435975551146930513823639420448676540033840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30764228467123136853729 : Int) * (49225790038585344553868117960278019570711905808535324892056934657685037152 : Int) * (204769934817201850432015548982158055544430311155947974435975551146930513823639420448676540033840385 : Int) = (1514393451221673794240788718355711750114109604458817644937256091161675627748394479089537754739808 : Int) * 853987208504813001996001 * 239781032757761480970413460014632973021812710270971887838212475915785380385 := rfl
  have hBridge23 : ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH2) = N3.frac (1514393451221673794240788718355711750114109604458817644937256091161675627748394479089537754739808) (204769934817201850432015548982158055544430311155947974435975551146930513823639420448676540033840385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204769934817201850432015548982158055544430311155947974435975551146930513823639420448676540033840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204769934817201850432015548982158055544430311155947974435975551146930513823639420448676540033840385 + (1514393451221673794240788718355711750114109604458817644937256091161675627748394479089537754739808 : Int) * 3) * (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 : Int) = (209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809 : Int) * 3 * 204769934817201850432015548982158055544430311155947974435975551146930513823639420448676540033840385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH2)) = N3.frac (209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809) (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809 : Int) * 614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 = (209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809 : Int) * 614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH2)) = q11EdgeS002G022082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 1 4 q11EdgeS002G022082P04LogH2 q11EdgeS002G022082P04LogH1 q11EdgeS002G022082P04LogH2_exact hBridge32
theorem q11EdgeS002G022082P04LogH0_exact : hsum (q11EdgeS002G022082P04LogY ^ 2) 0 6 = q11EdgeS002G022082P04LogH0 := by
  have hBridge1 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt2 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge6 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge8 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P04LogH0 = N3.frac (177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972) (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P04LogH1 = N3.frac (209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809) (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155) := rfl
  have hInt19 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30764228467123136853729 : Int) * (209313115170866871814737915137225190794772639969324427370787319420415540706884603885945153298059809 : Int) * (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) = (2146452165427268781798852161281878867160257906206287530368187699125424346860992114414811600341612081748987491880108892587 : Int) * 853987208504813001996001 * 614309804451605551296046646946474166633290933467843923307926653440791541470918261346029620101521155 := rfl
  have hBridge23 : ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH1) = N3.frac (2146452165427268781798852161281878867160257906206287530368187699125424346860992114414811600341612081748987491880108892587) (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 + (2146452165427268781798852161281878867160257906206287530368187699125424346860992114414811600341612081748987491880108892587 : Int) * 1) * (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) = (177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972 : Int) * 1 * 174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH1)) = N3.frac (177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972) (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972 : Int) * 174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 = (177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972 : Int) * 174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P04LogY ^ 2) * q11EdgeS002G022082P04LogH1)) = q11EdgeS002G022082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 0 5 q11EdgeS002G022082P04LogH1 q11EdgeS002G022082P04LogH0 q11EdgeS002G022082P04LogH1_exact hBridge32
theorem q11EdgeS002G022082P04LogP0_exact : (q11EdgeS002G022082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P04LogP0 := by
  have hBridge1 : q11EdgeS002G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P04LogP1_exact : (q11EdgeS002G022082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P04LogP1 := by
  have hBridge1 : q11EdgeS002G022082P04LogP1 = N3.frac (30764228467123136853729) (853987208504813001996001) := rfl
  have hBridge2 : q11EdgeS002G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt4 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge8 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge10 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30764228467123136853729 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 1 * 853987208504813001996001 := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogP0 * (q11EdgeS002G022082P04LogY ^ 2)) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30764228467123136853729 : Int) * 853987208504813001996001 = (30764228467123136853729 : Int) * 853987208504813001996001 := rfl
  have hBridge19 : (q11EdgeS002G022082P04LogP0 * (q11EdgeS002G022082P04LogY ^ 2)) = q11EdgeS002G022082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 0 q11EdgeS002G022082P04LogP0 q11EdgeS002G022082P04LogP1 q11EdgeS002G022082P04LogP0_exact hBridge19
theorem q11EdgeS002G022082P04LogP2_exact : (q11EdgeS002G022082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P04LogP2 := by
  have hBridge1 : q11EdgeS002G022082P04LogP2 = N3.frac (946437753177349590690668196491632277141205441) (729294152289842956528162809294630509610019992001) := rfl
  have hBridge2 : q11EdgeS002G022082P04LogP1 = N3.frac (30764228467123136853729) (853987208504813001996001) := rfl
  have hBridge3 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt4 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge8 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge10 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge9.trans hBridge8
  have hInt11 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729294152289842956528162809294630509610019992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30764228467123136853729 : Int) * (30764228467123136853729 : Int) * (729294152289842956528162809294630509610019992001 : Int) = (946437753177349590690668196491632277141205441 : Int) * 853987208504813001996001 * 853987208504813001996001 := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogP1 * (q11EdgeS002G022082P04LogY ^ 2)) = N3.frac (946437753177349590690668196491632277141205441) (729294152289842956528162809294630509610019992001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729294152289842956528162809294630509610019992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729294152289842956528162809294630509610019992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (946437753177349590690668196491632277141205441 : Int) * 729294152289842956528162809294630509610019992001 = (946437753177349590690668196491632277141205441 : Int) * 729294152289842956528162809294630509610019992001 := rfl
  have hBridge19 : (q11EdgeS002G022082P04LogP1 * (q11EdgeS002G022082P04LogY ^ 2)) = q11EdgeS002G022082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 1 q11EdgeS002G022082P04LogP1 q11EdgeS002G022082P04LogP2 q11EdgeS002G022082P04LogP1_exact hBridge19
theorem q11EdgeS002G022082P04LogP3_exact : (q11EdgeS002G022082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P04LogP3 := by
  have hBridge1 : q11EdgeS002G022082P04LogP3 = N3.frac (29116427268658679344713255423304198057520168161390280751667155939489) (622807877292886963559515480557488241615097948755771137242110327053988001) := rfl
  have hBridge2 : q11EdgeS002G022082P04LogP2 = N3.frac (946437753177349590690668196491632277141205441) (729294152289842956528162809294630509610019992001) := rfl
  have hBridge3 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt4 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge8 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge10 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge9.trans hBridge8
  have hInt11 : (729294152289842956528162809294630509610019992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622807877292886963559515480557488241615097948755771137242110327053988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (946437753177349590690668196491632277141205441 : Int) * (30764228467123136853729 : Int) * (622807877292886963559515480557488241615097948755771137242110327053988001 : Int) = (29116427268658679344713255423304198057520168161390280751667155939489 : Int) * 729294152289842956528162809294630509610019992001 * 853987208504813001996001 := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogP2 * (q11EdgeS002G022082P04LogY ^ 2)) = N3.frac (29116427268658679344713255423304198057520168161390280751667155939489) (622807877292886963559515480557488241615097948755771137242110327053988001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622807877292886963559515480557488241615097948755771137242110327053988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622807877292886963559515480557488241615097948755771137242110327053988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29116427268658679344713255423304198057520168161390280751667155939489 : Int) * 622807877292886963559515480557488241615097948755771137242110327053988001 = (29116427268658679344713255423304198057520168161390280751667155939489 : Int) * 622807877292886963559515480557488241615097948755771137242110327053988001 := rfl
  have hBridge19 : (q11EdgeS002G022082P04LogP2 * (q11EdgeS002G022082P04LogY ^ 2)) = q11EdgeS002G022082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 2 q11EdgeS002G022082P04LogP2 q11EdgeS002G022082P04LogP3 q11EdgeS002G022082P04LogP2_exact hBridge19
theorem q11EdgeS002G022082P04LogP4_exact : (q11EdgeS002G022082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P04LogP4 := by
  have hBridge1 : q11EdgeS002G022082P04LogP4 = N3.frac (895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481) (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001) := rfl
  have hBridge2 : q11EdgeS002G022082P04LogP3 = N3.frac (29116427268658679344713255423304198057520168161390280751667155939489) (622807877292886963559515480557488241615097948755771137242110327053988001) := rfl
  have hBridge3 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt4 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge8 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge10 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge9.trans hBridge8
  have hInt11 : (622807877292886963559515480557488241615097948755771137242110327053988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29116427268658679344713255423304198057520168161390280751667155939489 : Int) * (30764228467123136853729 : Int) * (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 : Int) = (895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481 : Int) * 622807877292886963559515480557488241615097948755771137242110327053988001 * 853987208504813001996001 := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogP3 * (q11EdgeS002G022082P04LogY ^ 2)) = N3.frac (895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481) (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481 : Int) * 531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 = (895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481 : Int) * 531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 := rfl
  have hBridge19 : (q11EdgeS002G022082P04LogP3 * (q11EdgeS002G022082P04LogY ^ 2)) = q11EdgeS002G022082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 3 q11EdgeS002G022082P04LogP3 q11EdgeS002G022082P04LogP4 q11EdgeS002G022082P04LogP3_exact hBridge19
theorem q11EdgeS002G022082P04LogP5_exact : (q11EdgeS002G022082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P04LogP5 := by
  have hBridge1 : q11EdgeS002G022082P04LogP5 = N3.frac (27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649) (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001) := rfl
  have hBridge2 : q11EdgeS002G022082P04LogP4 = N3.frac (895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481) (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001) := rfl
  have hBridge3 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt4 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge8 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge10 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge9.trans hBridge8
  have hInt11 : (531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (895744420639389705248944329230353414784274885791350432272917474328755905987177290568004481 : Int) * (30764228467123136853729 : Int) * (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 : Int) = (27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649 : Int) * 531869960564160650472767659693917027388130678327137595937598834147871464476985507658900103984001 * 853987208504813001996001 := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogP4 * (q11EdgeS002G022082P04LogY ^ 2)) = N3.frac (27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649) (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649 : Int) * 454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 = (27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649 : Int) * 454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 := rfl
  have hBridge19 : (q11EdgeS002G022082P04LogP4 * (q11EdgeS002G022082P04LogY ^ 2)) = q11EdgeS002G022082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 4 q11EdgeS002G022082P04LogP4 q11EdgeS002G022082P04LogP5 q11EdgeS002G022082P04LogP4_exact hBridge19
theorem q11EdgeS002G022082P04LogP6_exact : (q11EdgeS002G022082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P04LogP6 := by
  have hBridge1 : q11EdgeS002G022082P04LogP6 = N3.frac (847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121) (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001) := rfl
  have hBridge2 : q11EdgeS002G022082P04LogP5 = N3.frac (27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649) (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001) := rfl
  have hBridge3 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hInt4 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge8 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge10 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge9.trans hBridge8
  have hInt11 : (454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27556886004701034261429152833797726404977150152998703713604260975478625319709603467922221979142023526104313559649 : Int) * (30764228467123136853729 : Int) * (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 : Int) = (847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121 : Int) * 454210142909752530224591337337836819900209308187340838888675703887687859983304682097092792197546579124355763265169980001 * 853987208504813001996001 := rfl
  have hBridge15 : (q11EdgeS002G022082P04LogP5 * (q11EdgeS002G022082P04LogY ^ 2)) = N3.frac (847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121) (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121 : Int) * 387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 = (847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121 : Int) * 387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 := rfl
  have hBridge19 : (q11EdgeS002G022082P04LogP5 * (q11EdgeS002G022082P04LogY ^ 2)) = q11EdgeS002G022082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04LogY ^ 2) 5 q11EdgeS002G022082P04LogP5 q11EdgeS002G022082P04LogP6 q11EdgeS002G022082P04LogP5_exact hBridge19
def q11EdgeS002G022082P04LogPositive : QI := ⟨((550873999639 : Rat) / 549755813888), ((1101748001173 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P04LogPositive_exact : logPos q11EdgeS002G022082P04LogArgument q11EdgeS002G022082P04LogK = q11EdgeS002G022082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P04LogArgument q11EdgeS002G022082P04LogK q11EdgeS002G022082P04LogDown q11EdgeS002G022082P04LogUp q11EdgeS002G022082P04LogY q11EdgeS002G022082P04LogH0 q11EdgeS002G022082P04LogP6 q11EdgeS002G022082P04LogPositive
    q11EdgeS002G022082P04LogDown_exact q11EdgeS002G022082P04LogUp_exact q11EdgeS002G022082P04LogY_exact q11EdgeS002G022082P04LogH0_exact q11EdgeS002G022082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P04LogDown = N3.frac (374358469361) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G022082P04LogUp = N3.frac (748716938723) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P04LogY = N3.frac (-175397344527) (924114283249) := rfl
  have hBridge7 : q11EdgeS002G022082P04LogH0 = N3.frac (177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972) (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385) := rfl
  have hBridge8 : q11EdgeS002G022082P04LogP6 = N3.frac (847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121) (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374358469361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374358469360 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924114283249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924114283248 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175397344527 : Int) * 1 < (0 : Int) * 924114283249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175397344526 rfl
  have hBridge16 : q11EdgeS002G022082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082P04LogY) = N3.frac (175397344527) (924114283249) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175397344527) (924114283249))
  have hInt18 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175397344527 : Int) * (177017357185681992918266517036349054528740841558332510502508333695885250440433294721795536596397045044625956348970551192972 : Int) * (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 : Int) = (-31048374385556083623345166440232830099408267010302766912233300102945868513758357085480502348449089456576996955587250809370800745064244 : Int) * 924114283249 * 174870905020254724136467664875067175661580583652126222972140145996759826093572302607380724996055432962876968857090442300385 := rfl
  have hBridge22 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0) = N3.frac (-31048374385556083623345166440232830099408267010302766912233300102945868513758357085480502348449089456576996955587250809370800745064244) (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31048374385556083623345166440232830099408267010302766912233300102945868513758357085480502348449089456576996955587250809370800745064244 : Int) * (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 : Int) = (-62096748771112167246690332880465660198816534020605533824466600205891737027516714170961004696898178913153993911174501618741601490128488 : Int) * 1 * 161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) = N3.frac (-62096748771112167246690332880465660198816534020605533824466600205891737027516714170961004696898178913153993911174501618741601490128488) (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358454367754384397059684893670870246033479966994819390239597828687344101552059702248254833394391307031589146756505451901124599192415813460655487702064307249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175397344527 : Int) * (847766336891090722290988662175438353526867349705318558556139892024225411001765813522893820055600250189156321063098852000073450229581121 : Int) * (358454367754384397059684893670870246033479966994819390239597828687344101552059702248254833394391307031589146756505451901124599192415813460655487702064307249 : Int) = (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767 : Int) * 924114283249 * 387889652018071745036739172612401005442518538196462735798531757433630850991928257374704701223722820034459054636130050266443308155287358251976001 := rfl
  have hBridge32 : ((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) = N3.frac (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767) (358454367754384397059684893670870246033479966994819390239597828687344101552059702248254833394391307031589146756505451901124599192415813460655487702064307249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (924114283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175397344527 : Int) * (-175397344527 : Int) * (853987208504813001996001 : Int) = (30764228467123136853729 : Int) * 924114283249 * 924114283249 := rfl
  have hBridge37 : (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) = N3.frac (30764228467123136853729) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082P04LogY ^ 2) = (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogY) := pow_two q11EdgeS002G022082P04LogY
  have hBridge39 : (q11EdgeS002G022082P04LogY ^ 2) = N3.frac (30764228467123136853729) (853987208504813001996001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 853987208504813001996001 - (30764228467123136853729 : Int) * 1) * (853987208504813001996001 : Int) = (823222980037689865142272 : Int) * 1 * 853987208504813001996001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2)) = N3.frac (823222980037689865142272) (853987208504813001996001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (358454367754384397059684893670870246033479966994819390239597828687344101552059702248254833394391307031589146756505451901124599192415813460655487702064307249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (853987208504813001996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (345541326487710778280599939143576659310735692132860364298554818165141450512356076452887308384016502050269048565328096681231018702049857815845988544416841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (823222980037689865142272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767 : Int) * 853987208504813001996001 * (345541326487710778280599939143576659310735692132860364298554818165141450512356076452887308384016502050269048565328096681231018702049857815845988544416841728 : Int) = (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767 : Int) * 358454367754384397059684893670870246033479966994819390239597828687344101552059702248254833394391307031589146756505451901124599192415813460655487702064307249 * (823222980037689865142272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))) = N3.frac (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767) (345541326487710778280599939143576659310735692132860364298554818165141450512356076452887308384016502050269048565328096681231018702049857815845988544416841728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (345541326487710778280599939143576659310735692132860364298554818165141450512356076452887308384016502050269048565328096681231018702049857815845988544416841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767 : Int) * (172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 : Int) = (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767 : Int) * 1 * 345541326487710778280599939143576659310735692132860364298554818165141450512356076452887308384016502050269048565328096681231018702049857815845988544416841728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2)))) = N3.frac (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767) (172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G022082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G022082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G022082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((748716938723 : Int) * 549755813888 - (374358469361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G022082P04LogUp - q11EdgeS002G022082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748716938722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374358469361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (748716938722 : Int) = (1 : Int) * 1099511627776 * (374358469361 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082P04LogUp - q11EdgeS002G022082P04LogDown) / q11EdgeS002G022082P04LogDown) = N3.frac (1) (748716938722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62096748771112167246690332880465660198816534020605533824466600205891737027516714170961004696898178913153993911174501618741601490128488 : Int) * 172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 - (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767 : Int) * 161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865) * (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) = (-25559735344251303404998351503175927182972966330815181410746466812772682380450030558508176022490735912598142064952040037336467360377943201302312780157611907663 : Int) * 161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 * 172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) = N3.frac (-25559735344251303404998351503175927182972966330815181410746466812772682380450030558508176022490735912598142064952040037336467360377943201302312780157611907663) (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25559735344251303404998351503175927182972966330815181410746466812772682380450030558508176022490735912598142064952040037336467360377943201302312780157611907663 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640) * (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 : Int) = (6356429882162122983929800515385358524474953774090657443213236956722120305081241214423373885296412148848283731423485877424938455718928452176095758583381178412688482069605601 : Int) * 66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) + ((q11EdgeS002G022082P04LogK : Rat) * L2.lo)) = N3.frac (6356429882162122983929800515385358524474953774090657443213236956722120305081241214423373885296412148848283731423485877424938455718928452176095758583381178412688482069605601) (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62096748771112167246690332880465660198816534020605533824466600205891737027516714170961004696898178913153993911174501618741601490128488 : Int) * 172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 + (148695964270079389494485817127036174210801578087291151139358292312581643843784894599845442958331259378214848164964176250515065979223427126931874767 : Int) * 161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865) * (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) = (-25559735229755410917037221592421847995155112188497966283532280435466797299762164798793807180609744834683072343726606950314051647481342397300273892420068337073 : Int) * 161600701053896650222778036588687436167228318448139711296776849513373923366859456029978172536987744784761418500339828797988675031750865 * 172770663243855389140299969571788329655367846066430182149277409082570725256178038226443654192008251025134524282664048340615509351024928907922994272208420864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) = N3.frac (-25559735229755410917037221592421847995155112188497966283532280435466797299762164798793807180609744834683072343726606950314051647481342397300273892420068337073) (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748716938722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25559735229755410917037221592421847995155112188497966283532280435466797299762164798793807180609744834683072343726606950314051647481342397300273892420068337073 : Int) * 748716938722 + (1 : Int) * 66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640) * (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) = (-25559735229666569992104465260124787799133927683934211632050701743363304394946823420812383619153475235113125756308578809306495944495921552520786951390345323953 : Int) * 66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 * 748716938722 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) + ((q11EdgeS002G022082P04LogUp - q11EdgeS002G022082P04LogDown) / q11EdgeS002G022082P04LogDown)) = N3.frac (-25559735229666569992104465260124787799133927683934211632050701743363304394946823420812383619153475235113125756308578809306495944495921552520786951390345323953) (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-25559735229666569992104465260124787799133927683934211632050701743363304394946823420812383619153475235113125756308578809306495944495921552520786951390345323953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640) * (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 : Int) = (6356429893089774714755884619327171805865818110433587931087306009502322143170054113315716630293867532808948282430881391085304990865610520619756472825129585678265865644053279 : Int) * 66516705348884324819015488285138506917316620735575620127471802496789729223628544717180806863923176644676791848825658611136971100144597629550352794800242032640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) + ((q11EdgeS002G022082P04LogUp - q11EdgeS002G022082P04LogDown) / q11EdgeS002G022082P04LogDown)) + ((q11EdgeS002G022082P04LogK : Rat) * L2.hi)) = N3.frac (6356429893089774714755884619327171805865818110433587931087306009502322143170054113315716630293867532808948282430881391085304990865610520619756472825129585678265865644053279) (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1101747999278 : Int) * 6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 ≤ (6356429882162122983929800515385358524474953774090657443213236956722120305081241214423373885296412148848283731423485877424938455718928452176095758583381178412688482069605601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499029856505154010199557242160591145408517850190917585801604807141593938885065459009227606630774297149146139886150101483592705396434549689134684059192812758643689836773376 rfl
  have hInt115 : (6356429882162122983929800515385358524474953774090657443213236956722120305081241214423373885296412148848283731423485877424938455718928452176095758583381178412688482069605601 : Int) * 1099511627776 < ((1101747999278 : Int)+1) * 6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5844497493814167128088510411985460921138553676868219770715405166078251758863933632823963965932700038013664362054163105297505765305221565799905003555271187241356310163226623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) + ((q11EdgeS002G022082P04LogK : Rat) * L2.lo))) = N3.frac (1101747999278) 1099511627776 := root129_rdn_cert (1101747999278 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1101748001173 : Int)-1) * 6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 < (6356429893089774714755884619327171805865818110433587931087306009502322143170054113315716630293867532808948282430881391085304990865610520619756472825129585678265865644053279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938370681522448377540919300663152853256501272620258265570896871611709718905864461200639367935745931627677303882189534008605196499786677655543191094750959190735407760277503 rfl
  have hInt119 : (6356429893089774714755884619327171805865818110433587931087306009502322143170054113315716630293867532808948282430881391085304990865610520619756472825129585678265865644053279 : Int) * 1099511627776 ≤ (1101748001173 : Int) * 6343527350319321138288067654146052066547071527059137356517009973219845697748999091833191572563474335162810501940313206781098470701656115489039687614464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5405156668796872760747148353482899213290570254438879090946113101608135978843134630632552204627728403535133198058123672772493274201869437833496496519713040809264592239722496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) + ((q11EdgeS002G022082P04LogUp - q11EdgeS002G022082P04LogDown) / q11EdgeS002G022082P04LogDown)) + ((q11EdgeS002G022082P04LogK : Rat) * L2.hi))) = N3.frac (1101748001173) 1099511627776 := root129_rup_cert (1101748001173 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082P04LogPositive.lo = N3.frac (550873999639) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G022082P04LogPositive.hi = N3.frac (1101748001173) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1101747999278 : Int) * 549755813888 = (550873999639 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) + ((q11EdgeS002G022082P04LogK : Rat) * L2.lo))) = q11EdgeS002G022082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1101748001173 : Int) * 1099511627776 = (1101748001173 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082P04LogY * q11EdgeS002G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P04LogY) * q11EdgeS002G022082P04LogP6) / ((1 : Rat) - (q11EdgeS002G022082P04LogY ^ 2))))) + ((q11EdgeS002G022082P04LogUp - q11EdgeS002G022082P04LogDown) / q11EdgeS002G022082P04LogDown)) + ((q11EdgeS002G022082P04LogK : Rat) * L2.hi))) = q11EdgeS002G022082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082P04LogValue : QI := ⟨((550873999639 : Rat) / 549755813888), ((1101748001173 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P04LogValue_exact : logI q11EdgeS002G022082P04LogArgument = q11EdgeS002G022082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P04LogArgument q11EdgeS002G022082P04LogK q11EdgeS002G022082P04LogPositive q11EdgeS002G022082P04LogValue q11EdgeS002G022082P04LogK_exact q11EdgeS002G022082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P04LogArgument = N3.frac (68943247121548968594340336565389810752628921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (68943247121548968594340336565389810752628921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68943247121548968594340336565389810752628920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P04LogPositive.lo = N3.frac (550873999639) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G022082P04LogPositive.hi = N3.frac (1101748001173) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082P04LogValue.lo = N3.frac (550873999639) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G022082P04LogValue.hi = N3.frac (1101748001173) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (550873999639 : Int) * 549755813888 = (550873999639 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G022082P04LogPositive.lo = q11EdgeS002G022082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1101748001173 : Int) * 1099511627776 = (1101748001173 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082P04LogPositive.hi = q11EdgeS002G022082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P04AtanMagnitude : Rat := ((8254066289475653663339 : Rat) / 902018187450000000000)
def q11EdgeS002G022082P04AtanReduced : Rat := ((902018187450000000000 : Rat) / 8254066289475653663339)
def q11EdgeS002G022082P04AtanRatio : Rat := ((902018187450000000000 : Rat) / 8254066289475653663339)
def q11EdgeS002G022082P04AtanDown : Rat := ((30039118017 : Rat) / 274877906944)
def q11EdgeS002G022082P04AtanUp : Rat := ((120156472069 : Rat) / 1099511627776)
def q11EdgeS002G022082P04AtanIndex : Nat := 0
theorem q11EdgeS002G022082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P04AtanArgument = q11EdgeS002G022082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P04AtanArgument = N3.frac (8254066289475653663339) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (8254066289475653663339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8254066289475653663339 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P04AtanMagnitude = N3.frac (8254066289475653663339) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8254066289475653663339 : Int) * 902018187450000000000 = (8254066289475653663339 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082P04AtanArgument = q11EdgeS002G022082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P04AtanMagnitude = q11EdgeS002G022082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P04AtanMagnitude = N3.frac (8254066289475653663339) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (8254066289475653663339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7352048102025653663338 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (8254066289475653663339 : Int) = (902018187450000000000 : Int) * 1 * (8254066289475653663339 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P04AtanMagnitude) = N3.frac (902018187450000000000) (8254066289475653663339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P04AtanReduced = N3.frac (902018187450000000000) (8254066289475653663339) := rfl
  have hInt14 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 8254066289475653663339 = (902018187450000000000 : Int) * 8254066289475653663339 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P04AtanMagnitude) = q11EdgeS002G022082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P04AtanIndex_exact : atIdx q11EdgeS002G022082P04AtanReduced = q11EdgeS002G022082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P04AtanReduced = N3.frac (902018187450000000000) (8254066289475653663339) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8254066289475653663339 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8254066289475653663338 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (902018187450000000000 : Int) * 8 < (1 : Int) * 8254066289475653663339 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1037920789875653663338 rfl
  have hBridge13 : q11EdgeS002G022082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082P04AtanIndex]
theorem q11EdgeS002G022082P04AtanRatio_exact : (q11EdgeS002G022082P04AtanReduced - (q11EdgeS002G022082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P04AtanReduced * ((q11EdgeS002G022082P04AtanIndex : Rat) / 4)) = q11EdgeS002G022082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P04AtanReduced = N3.frac (902018187450000000000) (8254066289475653663339) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 1 - (0 : Int) * 8254066289475653663339) * (8254066289475653663339 : Int) = (902018187450000000000 : Int) * 8254066289475653663339 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082P04AtanReduced - ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (902018187450000000000) (8254066289475653663339) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8254066289475653663339 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082P04AtanReduced * ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P04AtanReduced * ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (902018187450000000000 : Int) * 1 * (8254066289475653663339 : Int) = (902018187450000000000 : Int) * 8254066289475653663339 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P04AtanReduced - ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P04AtanReduced * ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (902018187450000000000) (8254066289475653663339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P04AtanRatio = N3.frac (902018187450000000000) (8254066289475653663339) := rfl
  have hInt35 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8254066289475653663339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (902018187450000000000 : Int) * 8254066289475653663339 = (902018187450000000000 : Int) * 8254066289475653663339 := rfl
  have hBridge38 : ((q11EdgeS002G022082P04AtanReduced - ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P04AtanReduced * ((q11EdgeS002G022082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P04AtanDown_exact : rdn q11EdgeS002G022082P04AtanRatio = q11EdgeS002G022082P04AtanDown := by
  have hBridge1 : q11EdgeS002G022082P04AtanRatio = N3.frac (902018187450000000000) (8254066289475653663339) := rfl
  have hInt2 : 0 < (8254066289475653663339 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120156472068 : Int) * 8254066289475653663339 ≤ (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7904812846165570884948 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 < ((120156472068 : Int)+1) * 8254066289475653663339 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349253443310082778390 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P04AtanRatio) = N3.frac (120156472068) 1099511627776 := root129_rdn_cert (120156472068 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120156472068 : Int) * 274877906944 = (30039118017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P04AtanRatio) = q11EdgeS002G022082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P04AtanUp_exact : rup q11EdgeS002G022082P04AtanRatio = q11EdgeS002G022082P04AtanUp := by
  have hBridge1 : q11EdgeS002G022082P04AtanRatio = N3.frac (902018187450000000000) (8254066289475653663339) := rfl
  have hInt2 : 0 < (8254066289475653663339 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120156472069 : Int)-1) * 8254066289475653663339 < (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7904812846165570884947 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 ≤ (120156472069 : Int) * 8254066289475653663339 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349253443310082778391 rfl
  have hBridge5 : (rup q11EdgeS002G022082P04AtanRatio) = N3.frac (120156472069) 1099511627776 := root129_rup_cert (120156472069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P04AtanUp = N3.frac (120156472069) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120156472069 : Int) * 1099511627776 = (120156472069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P04AtanRatio) = q11EdgeS002G022082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P04AtanH0 : Rat := ((944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G022082P04AtanH1 : Rat := ((12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G022082P04AtanH2 : Rat := ((32933927846431321484679557993224342783503000837006136745099790278849117 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G022082P04AtanH3 : Rat := ((62221284324409135202460429675748801190224688391 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G022082P04AtanH4 : Rat := ((823015363483904271499895 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G022082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P04AtanP1 : Rat := ((902348611239254012289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G022082P04AtanP2 : Rat := ((814233016205410372387554643554384963019521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G022082P04AtanP3 : Rat := ((734722031398101056274221475681399439299570974817440287880893569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G022082P04AtanP4 : Rat := ((662975404678960070095796897656577528084731938121330485906164013594161666725827069441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G022082P04AtanP5 : Rat := ((598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G022082P04AtanP6 : Rat := ((539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G022082P04AtanH6_exact : hsum (-q11EdgeS002G022082P04AtanDown ^ 2) 6 0 = q11EdgeS002G022082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge8 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (-902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P04AtanH5_exact : hsum (-q11EdgeS002G022082P04AtanDown ^ 2) 5 1 = q11EdgeS002G022082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge8 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (-902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-902348611239254012289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH6)) = q11EdgeS002G022082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P04AtanDown ^ 2) 5 0 q11EdgeS002G022082P04AtanH6 q11EdgeS002G022082P04AtanH5 q11EdgeS002G022082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_551bc5f3d4875a2b : q11EdgeS002G022082P04AtanH4 = N3.frac (823015363483904271499895) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanH4_exact : hsum (-q11EdgeS002G022082P04AtanDown ^ 2) 4 2 = q11EdgeS002G022082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge8 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (-902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P04AtanH4 = N3.frac (823015363483904271499895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_551bc5f3d4875a2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-902348611239254012289 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-902348611239254012289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH5) = N3.frac (-902348611239254012289) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-902348611239254012289 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823015363483904271499895 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH5)) = N3.frac (823015363483904271499895) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823015363483904271499895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823015363483904271499895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH5)) = q11EdgeS002G022082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P04AtanDown ^ 2) 4 1 q11EdgeS002G022082P04AtanH5 q11EdgeS002G022082P04AtanH4 q11EdgeS002G022082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_28a1d4b51c52951b : q11EdgeS002G022082P04AtanH3 = N3.frac (62221284324409135202460429675748801190224688391) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanH3_exact : hsum (-q11EdgeS002G022082P04AtanDown ^ 2) 3 3 = q11EdgeS002G022082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge8 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (-902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P04AtanH3 = N3.frac (62221284324409135202460429675748801190224688391) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_28a1d4b51c52951b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P04AtanH4 = N3.frac (823015363483904271499895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_551bc5f3d4875a2b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-902348611239254012289 : Int) * (823015363483904271499895 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-82516307807585652014878997146997830088023295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH4) = N3.frac (-82516307807585652014878997146997830088023295) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-82516307807585652014878997146997830088023295 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62221284324409135202460429675748801190224688391 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH4)) = N3.frac (62221284324409135202460429675748801190224688391) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62221284324409135202460429675748801190224688391 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62221284324409135202460429675748801190224688391 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH4)) = q11EdgeS002G022082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P04AtanDown ^ 2) 3 2 q11EdgeS002G022082P04AtanH4 q11EdgeS002G022082P04AtanH3 q11EdgeS002G022082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e9aeaed0d1f69e46 : q11EdgeS002G022082P04AtanH2 = N3.frac (32933927846431321484679557993224342783503000837006136745099790278849117) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanH2_exact : hsum (-q11EdgeS002G022082P04AtanDown ^ 2) 2 4 = q11EdgeS002G022082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge8 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (-902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P04AtanH2 = N3.frac (32933927846431321484679557993224342783503000837006136745099790278849117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e9aeaed0d1f69e46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P04AtanH3 = N3.frac (62221284324409135202460429675748801190224688391) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_28a1d4b51c52951b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-902348611239254012289 : Int) * (62221284324409135202460429675748801190224688391 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-56145289499653348470040918796768441283592218312769710323971509636999 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH3) = N3.frac (-56145289499653348470040918796768441283592218312769710323971509636999) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-56145289499653348470040918796768441283592218312769710323971509636999 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32933927846431321484679557993224342783503000837006136745099790278849117 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH3)) = N3.frac (32933927846431321484679557993224342783503000837006136745099790278849117) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32933927846431321484679557993224342783503000837006136745099790278849117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32933927846431321484679557993224342783503000837006136745099790278849117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH3)) = q11EdgeS002G022082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P04AtanDown ^ 2) 2 3 q11EdgeS002G022082P04AtanH3 q11EdgeS002G022082P04AtanH2 q11EdgeS002G022082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9c056e2afd165dc7 : q11EdgeS002G022082P04AtanH1 = N3.frac (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanH1_exact : hsum (-q11EdgeS002G022082P04AtanDown ^ 2) 1 5 = q11EdgeS002G022082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge8 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (-902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P04AtanH1 = N3.frac (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9c056e2afd165dc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P04AtanH2 = N3.frac (32933927846431321484679557993224342783503000837006136745099790278849117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e9aeaed0d1f69e46
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-902348611239254012289 : Int) * (32933927846431321484679557993224342783503000837006136745099790278849117 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-29717884054881098626290175630569965815419791606662500319142300341291323087433576375494798813 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH2) = N3.frac (-29717884054881098626290175630569965815419791606662500319142300341291323087433576375494798813) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-29717884054881098626290175630569965815419791606662500319142300341291323087433576375494798813 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH2)) = N3.frac (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH2)) = q11EdgeS002G022082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P04AtanDown ^ 2) 1 4 q11EdgeS002G022082P04AtanH2 q11EdgeS002G022082P04AtanH1 q11EdgeS002G022082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3fa7b1f86525c97 : q11EdgeS002G022082P04AtanH0 = N3.frac (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanH0_exact : hsum (-q11EdgeS002G022082P04AtanDown ^ 2) 0 6 = q11EdgeS002G022082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge8 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (-902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P04AtanH0 = N3.frac (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b3fa7b1f86525c97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P04AtanH1 = N3.frac (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9c056e2afd165dc7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-902348611239254012289 : Int) * (12458987962055790995534754913710059574630785930162179802961198266999114837279853380963243439721 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3747450161669208856103097527720328303382243416657274039835680468487654846803912813675504278676068207371768921577123 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH1) = N3.frac (-3747450161669208856103097527720328303382243416657274039835680468487654846803912813675504278676068207371768921577123) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3747450161669208856103097527720328303382243416657274039835680468487654846803912813675504278676068207371768921577123 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH1)) = N3.frac (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P04AtanDown ^ 2)) * q11EdgeS002G022082P04AtanH1)) = q11EdgeS002G022082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P04AtanDown ^ 2) 0 5 q11EdgeS002G022082P04AtanH1 q11EdgeS002G022082P04AtanH0 q11EdgeS002G022082P04AtanH1_exact hBridge33
theorem q11EdgeS002G022082P04AtanP0_exact : (q11EdgeS002G022082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a072afc3e33e7723 : q11EdgeS002G022082P04AtanP1 = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanP1_exact : (q11EdgeS002G022082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P04AtanP1 = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a072afc3e33e7723
  have hBridge2 : q11EdgeS002G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge10 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (902348611239254012289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04AtanP0 * (q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (902348611239254012289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (902348611239254012289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P04AtanP0 * (q11EdgeS002G022082P04AtanDown ^ 2)) = q11EdgeS002G022082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04AtanDown ^ 2) 0 q11EdgeS002G022082P04AtanP0 q11EdgeS002G022082P04AtanP1 q11EdgeS002G022082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b9ba8422a358295 : q11EdgeS002G022082P04AtanP2 = N3.frac (814233016205410372387554643554384963019521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanP2_exact : (q11EdgeS002G022082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P04AtanP2 = N3.frac (814233016205410372387554643554384963019521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7b9ba8422a358295
  have hBridge2 : q11EdgeS002G022082P04AtanP1 = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a072afc3e33e7723
  have hBridge3 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge10 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (902348611239254012289 : Int) * (902348611239254012289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (814233016205410372387554643554384963019521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04AtanP1 * (q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (814233016205410372387554643554384963019521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (814233016205410372387554643554384963019521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (814233016205410372387554643554384963019521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P04AtanP1 * (q11EdgeS002G022082P04AtanDown ^ 2)) = q11EdgeS002G022082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04AtanDown ^ 2) 1 q11EdgeS002G022082P04AtanP1 q11EdgeS002G022082P04AtanP2 q11EdgeS002G022082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_def680d994a4369a : q11EdgeS002G022082P04AtanP3 = N3.frac (734722031398101056274221475681399439299570974817440287880893569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanP3_exact : (q11EdgeS002G022082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P04AtanP3 = N3.frac (734722031398101056274221475681399439299570974817440287880893569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_def680d994a4369a
  have hBridge2 : q11EdgeS002G022082P04AtanP2 = N3.frac (814233016205410372387554643554384963019521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7b9ba8422a358295
  have hBridge3 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge10 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (814233016205410372387554643554384963019521 : Int) * (902348611239254012289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (734722031398101056274221475681399439299570974817440287880893569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04AtanP2 * (q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (734722031398101056274221475681399439299570974817440287880893569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (734722031398101056274221475681399439299570974817440287880893569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (734722031398101056274221475681399439299570974817440287880893569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P04AtanP2 * (q11EdgeS002G022082P04AtanDown ^ 2)) = q11EdgeS002G022082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04AtanDown ^ 2) 2 q11EdgeS002G022082P04AtanP2 q11EdgeS002G022082P04AtanP3 q11EdgeS002G022082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_69a60c1a0b6c42fe : q11EdgeS002G022082P04AtanP4 = N3.frac (662975404678960070095796897656577528084731938121330485906164013594161666725827069441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanP4_exact : (q11EdgeS002G022082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P04AtanP4 = N3.frac (662975404678960070095796897656577528084731938121330485906164013594161666725827069441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_69a60c1a0b6c42fe
  have hBridge2 : q11EdgeS002G022082P04AtanP3 = N3.frac (734722031398101056274221475681399439299570974817440287880893569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_def680d994a4369a
  have hBridge3 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge10 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (734722031398101056274221475681399439299570974817440287880893569 : Int) * (902348611239254012289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (662975404678960070095796897656577528084731938121330485906164013594161666725827069441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04AtanP3 * (q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (662975404678960070095796897656577528084731938121330485906164013594161666725827069441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (662975404678960070095796897656577528084731938121330485906164013594161666725827069441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (662975404678960070095796897656577528084731938121330485906164013594161666725827069441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P04AtanP3 * (q11EdgeS002G022082P04AtanDown ^ 2)) = q11EdgeS002G022082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04AtanDown ^ 2) 3 q11EdgeS002G022082P04AtanP3 q11EdgeS002G022082P04AtanP4 q11EdgeS002G022082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e56225a8e4dbede2 : q11EdgeS002G022082P04AtanP5 = N3.frac (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanP5_exact : (q11EdgeS002G022082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P04AtanP5 = N3.frac (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e56225a8e4dbede2
  have hBridge2 : q11EdgeS002G022082P04AtanP4 = N3.frac (662975404678960070095796897656577528084731938121330485906164013594161666725827069441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_69a60c1a0b6c42fe
  have hBridge3 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge10 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (662975404678960070095796897656577528084731938121330485906164013594161666725827069441 : Int) * (902348611239254012289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04AtanP4 * (q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P04AtanP4 * (q11EdgeS002G022082P04AtanDown ^ 2)) = q11EdgeS002G022082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04AtanDown ^ 2) 4 q11EdgeS002G022082P04AtanP4 q11EdgeS002G022082P04AtanP5 q11EdgeS002G022082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b4bc00af2e72d0f : q11EdgeS002G022082P04AtanP6 = N3.frac (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanP6_exact : (q11EdgeS002G022082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P04AtanP6 = N3.frac (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7b4bc00af2e72d0f
  have hBridge2 : q11EdgeS002G022082P04AtanP5 = N3.frac (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e56225a8e4dbede2
  have hBridge3 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30039118017 : Int) * (30039118017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (902348611239254012289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P04AtanDown ^ 2) = (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanDown) := pow_two q11EdgeS002G022082P04AtanDown
  have hBridge10 : (q11EdgeS002G022082P04AtanDown ^ 2) = N3.frac (902348611239254012289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (598234935697842045793769628248961979840246229877186211185933765652900603888802092405760648516725870360449 : Int) * (902348611239254012289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P04AtanP5 * (q11EdgeS002G022082P04AtanDown ^ 2)) = N3.frac (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P04AtanP5 * (q11EdgeS002G022082P04AtanDown ^ 2)) = q11EdgeS002G022082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P04AtanDown ^ 2) 5 q11EdgeS002G022082P04AtanP5 q11EdgeS002G022082P04AtanP6 q11EdgeS002G022082P04AtanP5_exact hBridge19
def q11EdgeS002G022082P04AtanSeries : QI := ⟨((27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Rat) / (5005 * 2 ^ 494)), ((27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G022082P04AtanShifted : QI := ⟨((27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Rat) / (5005 * 2 ^ 494)), ((27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G022082P04AtanPositive : QI := ⟨((7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G022082P04AtanValue : QI := ⟨((1607427277929 : Rat) / 1099511627776), ((1607427277931 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f088845b04c2475d : q11EdgeS002G022082P04AtanSeries.lo = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7705de99a8e136d1 : q11EdgeS002G022082P04AtanSeries.hi = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanSeries_exact : atser q11EdgeS002G022082P04AtanRatio = q11EdgeS002G022082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P04AtanRatio q11EdgeS002G022082P04AtanDown q11EdgeS002G022082P04AtanUp q11EdgeS002G022082P04AtanH0 q11EdgeS002G022082P04AtanP6 q11EdgeS002G022082P04AtanSeries
    q11EdgeS002G022082P04AtanDown_exact q11EdgeS002G022082P04AtanUp_exact q11EdgeS002G022082P04AtanH0_exact q11EdgeS002G022082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P04AtanDown = N3.frac (30039118017) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G022082P04AtanUp = N3.frac (120156472069) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P04AtanH0 = N3.frac (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b3fa7b1f86525c97
  have hBridge7 : q11EdgeS002G022082P04AtanP6 = N3.frac (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7b4bc00af2e72d0f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (30039118017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30039118017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30039118017 : Int) * (944363323939072947189361304881985378881348982778917536407670129571175025279847717523480277479492214399537717095180637 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (28367841338732213578193232684203077053485301533858804495660897246194208185744304038475903023778373925580380274064889576776236829 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanH0) = N3.frac (28367841338732213578193232684203077053485301533858804495660897246194208185744304038475903023778373925580380274064889576776236829) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30039118017 : Int) * (539816463421752194376567042119560664097368298503857719991802224906715114471580893727538746593463571162130565495602085905557761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (16215610452245577811806421117542092613011741097871866580610287306495992139409483059243871451861308934929517898085339152988421898889279937 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanP6) = N3.frac (16215610452245577811806421117542092613011741097871866580610287306495992139409483059243871451861308934929517898085339152988421898889279937) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16215610452245577811806421117542092613011741097871866580610287306495992139409483059243871451861308934929517898085339152988421898889279937 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (16215610452245577811806421117542092613011741097871866580610287306495992139409483059243871451861308934929517898085339152988421898889279937 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanP6) / (13 : Rat)) = N3.frac (16215610452245577811806421117542092613011741097871866580610287306495992139409483059243871451861308934929517898085339152988421898889279937) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28367841338732213578193232684203077053485301533858804495660897246194208185744304038475903023778373925580380274064889576776236829 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (16215610452245577811806421117542092613011741097871866580610287306495992139409483059243871451861308934929517898085339152988421898889279937 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanH0) - ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanP6) / (13 : Rat))) = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28367841338732213578193232684203077053485301533858804495660897246194208185744304038475903023778373925580380274064889576776236829 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (16215610452245577811806421117542092613011741097871866580610287306495992139409483059243871451861308934929517898085339152988421898889279937 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27864375370919981023459843950632714941320700046781782513663455688021032316788772033511664445487760709396810891041800412400743890023294585648597738052417 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanH0) + ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanP6) / (13 : Rat))) = N3.frac (27864375370919981023459843950632714941320700046781782513663455688021032316788772033511664445487760709396810891041800412400743890023294585648597738052417) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((120156472069 : Int) * 274877906944 - (30039118017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G022082P04AtanUp - q11EdgeS002G022082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((27864375370919981023459843950632714941320700046781782513663455688021032316788772033511664445487760709396810891041800412400743890023294585648597738052417 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanH0) + ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P04AtanUp - q11EdgeS002G022082P04AtanDown)) = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082P04AtanSeries.lo = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f088845b04c2475d
  have hBridge52 : q11EdgeS002G022082P04AtanSeries.hi = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7705de99a8e136d1
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanH0) - ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanP6) / (13 : Rat))) = q11EdgeS002G022082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanH0) + ((q11EdgeS002G022082P04AtanDown * q11EdgeS002G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P04AtanUp - q11EdgeS002G022082P04AtanDown)) = q11EdgeS002G022082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85852b5c859e3c50 : q11EdgeS002G022082P04AtanShifted.lo = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0379e6c4bcab9e3c : q11EdgeS002G022082P04AtanShifted.hi = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanShifted_exact : atanS q11EdgeS002G022082P04AtanReduced = q11EdgeS002G022082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P04AtanReduced q11EdgeS002G022082P04AtanRatio q11EdgeS002G022082P04AtanIndex q11EdgeS002G022082P04AtanSeries q11EdgeS002G022082P04AtanShifted
    q11EdgeS002G022082P04AtanIndex_exact q11EdgeS002G022082P04AtanRatio_exact q11EdgeS002G022082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P04AtanSeries.lo = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f088845b04c2475d
  have hBridge5 : q11EdgeS002G022082P04AtanSeries.hi = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7705de99a8e136d1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082P04AtanSeries.lo) = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082P04AtanSeries.hi) = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082P04AtanShifted.lo = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85852b5c859e3c50
  have hBridge17 : q11EdgeS002G022082P04AtanShifted.hi = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0379e6c4bcab9e3c
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082P04AtanSeries.lo) = q11EdgeS002G022082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082P04AtanSeries.hi) = q11EdgeS002G022082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14ae0f49e560061a : q11EdgeS002G022082P04AtanPositive.lo = N3.frac (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86d0dd06b645a13d : q11EdgeS002G022082P04AtanPositive.hi = N3.frac (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P04AtanPositive_exact : atanP q11EdgeS002G022082P04AtanMagnitude = q11EdgeS002G022082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P04AtanMagnitude q11EdgeS002G022082P04AtanReduced q11EdgeS002G022082P04AtanShifted q11EdgeS002G022082P04AtanPositive
    q11EdgeS002G022082P04AtanReduced_exact q11EdgeS002G022082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P04AtanMagnitude = N3.frac (8254066289475653663339) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (8254066289475653663339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7352048102025653663338 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P04AtanShifted.lo = N3.frac (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85852b5c859e3c50
  have hBridge24 : q11EdgeS002G022082P04AtanShifted.hi = N3.frac (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0379e6c4bcab9e3c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (27864375371152802003626212749813474343463385659225940914318817409090399257390314410280148068287606226761443636362223863321663072138964389242275584662337 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P04AtanShifted.hi) = N3.frac (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (27864375370907495003411614855717623997060192635469763473018094350753962395562770119564319143532142928378877683161904683619218178875493500786452992500927 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P04AtanShifted.lo) = N3.frac (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P04AtanPositive.lo = N3.frac (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14ae0f49e560061a
  have hBridge46 : q11EdgeS002G022082P04AtanPositive.hi = N3.frac (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86d0dd06b645a13d
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P04AtanShifted.hi) = q11EdgeS002G022082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P04AtanShifted.lo) = q11EdgeS002G022082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P04AtanValue_exact : atanI q11EdgeS002G022082P04AtanArgument = q11EdgeS002G022082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P04AtanArgument q11EdgeS002G022082P04AtanMagnitude q11EdgeS002G022082P04AtanPositive q11EdgeS002G022082P04AtanValue
    q11EdgeS002G022082P04AtanMagnitude_exact q11EdgeS002G022082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P04AtanArgument = N3.frac (8254066289475653663339) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (8254066289475653663339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8254066289475653663339 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P04AtanPositive.lo = N3.frac (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14ae0f49e560061a
  have hBridge10 : q11EdgeS002G022082P04AtanPositive.hi = N3.frac (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86d0dd06b645a13d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1607427277929 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4162519332761613427672748445672151651424567324015660152759673197442223996257173506843045362718266631360496998545505186855690721523639577993094009645709442032894738432 rfl
  have hInt13 : (7138114822269179931800927974606931982684778438661003232407244855797625302261451728667308694444272661482366479947629570922222873404465697403334477974992438469822181507 : Int) * 1099511627776 < ((1607427277929 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 720090509216993171722530971551222523660349458496271287880976984721833988990616158376370901604476279781669810911569859266720877937247255743775468754290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P04AtanPositive.lo) = N3.frac (1607427277929) 1099511627776 := root129_rdn_cert (1607427277929 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1607427277931 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4424370178765882332011555878397466084310904822504358717308746934034317664973176041918563817248825604008028534837291048795369202541020625610594607478469607343075098623 rfl
  have hInt17 : (7138114822273858791540127513190906633922172183154578932042830325680041924755249925308640247736361358389063650403465681941374505129048109538392615076938024066729185149 : Int) * 1099511627776 ≤ (1607427277931 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 458239663212724267383723538825908090774011960007572723331903248129740320274613623300852447073917307134138274619783997327042396919866208126274870921530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G022082P04AtanPositive.hi) = N3.frac (1607427277931) 1099511627776 := root129_rup_cert (1607427277931 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P04AtanValue.lo = N3.frac (1607427277929) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082P04AtanValue.hi = N3.frac (1607427277931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607427277929 : Int) * 1099511627776 = (1607427277929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P04AtanPositive.lo) = q11EdgeS002G022082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607427277931 : Int) * 1099511627776 = (1607427277931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P04AtanPositive.hi) = q11EdgeS002G022082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P04 : EV := ⟨⟨((-305957464863 : Rat) / 549755813888), ((-305957464085 : Rat) / 549755813888)⟩, ⟨((550873999639 : Rat) / 1099511627776), ((1101748001173 : Rat) / 2199023255552)⟩, ⟨((1607427277929 : Rat) / 1099511627776), ((1607427277931 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082P04AtU_exact : edge q11EdgeS002G022082P04U q11EdgeS002G022082Y = q11EdgeS002G022082P04 := by
  refine q11Edge082_exact q11EdgeS002G022082P04U q11EdgeS002G022082Y q11EdgeS002G022082P04LogArgument q11EdgeS002G022082P04AtanArgument q11EdgeS002G022082P04LogValue q11EdgeS002G022082P04AtanValue q11EdgeS002G022082P04
    q11EdgeS002G022082P04LogArgument_exact q11EdgeS002G022082P04AtanArgument_exact q11EdgeS002G022082P04LogValue_exact q11EdgeS002G022082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P04U = N3.frac (8254066289475653663339) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (8254066289475653663339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8254066289475653663339 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P04LogValue.lo = N3.frac (550873999639) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G022082P04LogValue.hi = N3.frac (1101748001173) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (550873999639 : Int) * (1099511627776 : Int) = (550873999639 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.lo) = N3.frac (550873999639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1101748001173 : Int) * (2199023255552 : Int) = (1101748001173 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.hi) = N3.frac (1101748001173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P04AtanValue.lo = N3.frac (1607427277929) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082P04AtanValue.hi = N3.frac (1607427277931) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((550873999639 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548637628137 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.lo) - (1 : Rat)) = N3.frac (-548637628137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8254066289475653663339 : Int) * (-548637628137 : Int) * (5531676600920044015885934919680000 : Int) = (-4528491351543491071261984071769443 : Int) * 5031030560458060805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4528491351543491071261984071769443) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1607427277929 : Int) * (8643244688937568774821773312 : Int) = (2265513499523756202798515625 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.lo) = N3.frac (2265513499523756202798515625) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4528491351543491071261984071769443 : Int) * 8643244688937568774821773312 + (2265513499523756202798515625 : Int) * 5531676600920044015885934919680000) * (5531676600920044015885934919680000 : Int) = (-3078562711848287101470934071769443 : Int) * 5531676600920044015885934919680000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.lo)) = N3.frac (-3078562711848287101470934071769443) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1101748001173 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1097275254379 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1097275254379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8254066289475653663339 : Int) * (-1097275254379 : Int) * (11063353201840088031771869839360000 : Int) = (-9056982687445526523967604451511481 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9056982687445526523967604451511481) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1607427277931 : Int) * (8643244688937568774821773312 : Int) = (2265513499526575009634296875 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.hi) = N3.frac (2265513499526575009634296875) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9056982687445526523967604451511481 : Int) * 8643244688937568774821773312 + (2265513499526575009634296875 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (-6157125408051510511635704451511481 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.hi)) = N3.frac (-6157125408051510511635704451511481) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531676600920044015885934919680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-611914929726 : Int) * 5531676600920044015885934919680000 ≤ (-3078562711848287101470934071769443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4140288429977088805396772900831232 rfl
  have hInt80 : (-3078562711848287101470934071769443 : Int) * 1099511627776 < ((-611914929726 : Int)+1) * 5531676600920044015885934919680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1391388170942955210489162018848767 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.lo))) = N3.frac (-611914929726) 1099511627776 := root129_rdn_cert (-611914929726 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-611914928170 : Int)-1) * 11063353201840088031771869839360000 < (-6157125408051510511635704451511481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6695793885852508808497970748063743 rfl
  have hInt84 : (-6157125408051510511635704451511481 : Int) * 1099511627776 ≤ (-611914928170 : Int) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4367559315987579223273899091296256 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.hi))) = N3.frac (-611914928170) 1099511627776 := root129_rup_cert (-611914928170 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P04.g.lo = N3.frac (-305957464863) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-611914929726 : Int) * 549755813888 = (-305957464863 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.lo))) = q11EdgeS002G022082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P04.g.hi = N3.frac (-305957464085) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-611914928170 : Int) * 549755813888 = (-305957464085 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P04AtanValue.hi))) = q11EdgeS002G022082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P04.l.lo = N3.frac (550873999639) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (550873999639 : Int) * 1099511627776 = (550873999639 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.lo) = q11EdgeS002G022082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P04.l.hi = N3.frac (1101748001173) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1101748001173 : Int) * 2199023255552 = (1101748001173 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P04LogValue.hi) = q11EdgeS002G022082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P04.a.lo = N3.frac (1607427277929) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607427277929 : Int) * 1099511627776 = (1607427277929 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082P04AtanValue.lo = q11EdgeS002G022082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P04.a.hi = N3.frac (1607427277931) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1607427277931 : Int) * 1099511627776 = (1607427277931 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082P04AtanValue.hi = q11EdgeS002G022082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P04_exact : edge (q11EdgeS002G022082X - pinnedEdge 4) q11EdgeS002G022082Y = q11EdgeS002G022082P04 := by
  rw [q11EdgeS002G022082P04U_exact]
  exact q11EdgeS002G022082P04AtU_exact

end Li2Lean.P0.Q11Data
end
