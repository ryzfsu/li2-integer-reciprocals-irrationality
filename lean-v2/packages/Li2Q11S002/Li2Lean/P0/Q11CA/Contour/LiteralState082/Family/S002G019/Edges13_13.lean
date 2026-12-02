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
def q11EdgeS002G019082F04U : Rat := ((8664790243235544833221 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082F04LogArgument : Rat := ((75126497683346723502725872493863108705234841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082F04AtanArgument : Rat := ((8664790243235544833221 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082F04U_exact : q11EdgeS002G019082X + frequencyEdge 4 = q11EdgeS002G019082F04U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 2 + (9 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (8664790243235544833221 : Int) * 1257308437913362645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G019082X + frequencyEdge 4) = N3.frac (8664790243235544833221) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082F04U = N3.frac (8664790243235544833221) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8664790243235544833221 : Int) * 1257308437913362645000 = (8664790243235544833221 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X + frequencyEdge 4) = q11EdgeS002G019082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082F04LogArgument_exact : q11EdgeS002G019082F04U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082F04LogArgument := by
  have hBridge1 : q11EdgeS002G019082F04U = N3.frac (8664790243235544833221) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8664790243235544833221 : Int) * (8664790243235544833221 : Int) * (1580824508048140089032503051281396025000000 : Int) = (75078589959269892194420247493863108705234841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082F04U * q11EdgeS002G019082F04U) = N3.frac (75078589959269892194420247493863108705234841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04U ^ 2) = (q11EdgeS002G019082F04U * q11EdgeS002G019082F04U) := pow_two q11EdgeS002G019082F04U
  have hBridge8 : (q11EdgeS002G019082F04U ^ 2) = N3.frac (75078589959269892194420247493863108705234841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((75078589959269892194420247493863108705234841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (75126497683346723502725872493863108705234841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082F04U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (75126497683346723502725872493863108705234841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082F04LogArgument = N3.frac (75126497683346723502725872493863108705234841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75126497683346723502725872493863108705234841 : Int) * 1580824508048140089032503051281396025000000 = (75126497683346723502725872493863108705234841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082F04U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082F04AtanArgument_exact : q11EdgeS002G019082F04U / q11EdgeS002G019082Y = q11EdgeS002G019082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G019082F04U = N3.frac (8664790243235544833221) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8664790243235544833221 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (8664790243235544833221 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082F04U / q11EdgeS002G019082Y) = N3.frac (8664790243235544833221) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082F04AtanArgument = N3.frac (8664790243235544833221) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8664790243235544833221 : Int) * 218878331675000000000 = (8664790243235544833221 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082F04U / q11EdgeS002G019082Y) = q11EdgeS002G019082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082F04LogK : Int := 6
def q11EdgeS002G019082F04LogDown : Rat := ((816449514719 : Rat) / 1099511627776)
def q11EdgeS002G019082F04LogUp : Rat := ((25514047335 : Rat) / 34359738368)
def q11EdgeS002G019082F04LogY : Rat := ((-283062113057 : Rat) / 1915961142495)
theorem q11EdgeS002G019082F04LogK_exact : logRed q11EdgeS002G019082F04LogArgument = q11EdgeS002G019082F04LogK := by
  have hBridge1 : q11EdgeS002G019082F04LogArgument = N3.frac (75126497683346723502725872493863108705234841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-454806198177749972228106195829938350353239 : Int) * 75126497683346723502725872493863108705234841 + (21614035346630622026580634953622839792295552 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082F04LogArgument.num = (75126497683346723502725872493863108705234841 : Int) ∧ q11EdgeS002G019082F04LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (-454806198177749972228106195829938350353239) (21614035346630622026580634953622839792295552) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75126497683346723502725872493863108705234841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75126497683346723502725872493863108705234841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75126497683346723502725872493863108705234841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50586384257540482849040097641004672800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75126497683346723502725872493863108705234841 : Int) * 1 * (50586384257540482849040097641004672800000000 : Int) = (75126497683346723502725872493863108705234841 : Int) * 1580824508048140089032503051281396025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082F04LogArgument / pow2z (5 : Int)) = N3.frac (75126497683346723502725872493863108705234841) (50586384257540482849040097641004672800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50586384257540482849040097641004672800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50586384257540482849040097641004672799999999 rfl
  have hInt41 : (4 : Int) * 50586384257540482849040097641004672800000000 < (75126497683346723502725872493863108705234841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23033956019878239112017226917570634915704522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G019082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75126497683346723502725872493863108705234841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G019082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G019082F04LogDown_exact : rdn (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK) = q11EdgeS002G019082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogArgument = N3.frac (75126497683346723502725872493863108705234841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101172768515080965698080195282009345600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75126497683346723502725872493863108705234841 : Int) * 1 * (101172768515080965698080195282009345600000000 : Int) = (75126497683346723502725872493863108705234841 : Int) * 1580824508048140089032503051281396025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK) = N3.frac (75126497683346723502725872493863108705234841) (101172768515080965698080195282009345600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101172768515080965698080195282009345600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816449514719 : Int) * 101172768515080965698080195282009345600000000 ≤ (75126497683346723502725872493863108705234841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10872288686859930895967656665637913858543616 rfl
  have hInt18 : (75126497683346723502725872493863108705234841 : Int) * 1099511627776 < ((816449514719 : Int)+1) * 101172768515080965698080195282009345600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90300479828221034802112538616371431741456383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK)) = N3.frac (816449514719) 1099511627776 := root129_rdn_cert (816449514719 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F04LogDown = N3.frac (816449514719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816449514719 : Int) * 1099511627776 = (816449514719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK)) = q11EdgeS002G019082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F04LogUp_exact : rup (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK) = q11EdgeS002G019082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogArgument = N3.frac (75126497683346723502725872493863108705234841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101172768515080965698080195282009345600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75126497683346723502725872493863108705234841 : Int) * 1 * (101172768515080965698080195282009345600000000 : Int) = (75126497683346723502725872493863108705234841 : Int) * 1580824508048140089032503051281396025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK) = N3.frac (75126497683346723502725872493863108705234841) (101172768515080965698080195282009345600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101172768515080965698080195282009345600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816449514720 : Int)-1) * 101172768515080965698080195282009345600000000 < (75126497683346723502725872493863108705234841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10872288686859930895967656665637913858543615 rfl
  have hInt18 : (75126497683346723502725872493863108705234841 : Int) * 1099511627776 ≤ (816449514720 : Int) * 101172768515080965698080195282009345600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90300479828221034802112538616371431741456384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK)) = N3.frac (816449514720) 1099511627776 := root129_rup_cert (816449514720 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F04LogUp = N3.frac (25514047335) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816449514720 : Int) * 34359738368 = (25514047335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082F04LogArgument / pow2z q11EdgeS002G019082F04LogK)) = q11EdgeS002G019082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F04LogY_exact : logCoordinate q11EdgeS002G019082F04LogDown = q11EdgeS002G019082F04LogY := by
  have hBridge1 : q11EdgeS002G019082F04LogDown = N3.frac (816449514719) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816449514719 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283062113057 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082F04LogDown - (1 : Rat)) = N3.frac (-283062113057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816449514719 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915961142495 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082F04LogDown + (1 : Rat)) = N3.frac (1915961142495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283062113057 : Int) * 1099511627776 * (1915961142495 : Int) = (-283062113057 : Int) * 1099511627776 * (1915961142495 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082F04LogDown - (1 : Rat)) / (q11EdgeS002G019082F04LogDown + (1 : Rat))) = N3.frac (-283062113057) (1915961142495) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082F04LogDown = ((q11EdgeS002G019082F04LogDown - (1 : Rat)) / (q11EdgeS002G019082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082F04LogDown = N3.frac (-283062113057) (1915961142495) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt23 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283062113057 : Int) * 1915961142495 = (-283062113057 : Int) * 1915961142495 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082F04LogDown = q11EdgeS002G019082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082F04LogH0 : Rat := ((17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356 : Rat) / 17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375)
def q11EdgeS002G019082F04LogH1 : Rat := ((1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269 : Rat) / 4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375)
def q11EdgeS002G019082F04LogH2 : Rat := ((257960669420303969835699687788215331448097225224277890318510225181959613856 : Rat) / 1269666473960945187463314934170246200863303662230438246644550131974911859375)
def q11EdgeS002G019082F04LogH3 : Rat := ((50264172950335036398934287068746453397388639390269 : Rat) / 345872679293989754651797988604213405606011067099375)
def q11EdgeS002G019082F04LogH4 : Rat := ((1522262797544179529334908 : Rat) / 13459992698352734214358425)
def q11EdgeS002G019082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F04LogP1 : Rat := ((80124159848293849885249 : Rat) / 3670907099550745694825025)
def q11EdgeS002G019082F04LogP2 : Rat := ((6419880991394944333458101014319364850467792001 : Rat) / 13475558933532068363057064491073249569065366250625)
def q11EdgeS002G019082F04LogP3 : Rat := ((514387570761551713565692341030681131975121179730888300571464250093249 : Rat) / 49467524959517344966103179253386215618050792034952139479657797349671890625)
def q11EdgeS002G019082F04LogP4 : Rat := ((41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001 : Rat) / 181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625)
def q11EdgeS002G019082F04LogP5 : Rat := ((3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249 : Rat) / 666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625)
def q11EdgeS002G019082F04LogP6 : Rat := ((264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001 : Rat) / 2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625)
theorem q11EdgeS002G019082F04LogH6_exact : hsum (q11EdgeS002G019082F04LogY ^ 2) 6 0 = q11EdgeS002G019082F04LogH6 := by
  have hBridge1 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt2 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge6 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge8 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082F04LogH5_exact : hsum (q11EdgeS002G019082F04LogY ^ 2) 5 1 = q11EdgeS002G019082F04LogH5 := by
  have hBridge1 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt2 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge6 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge8 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80124159848293849885249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3670907099550745694825025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH6)) = q11EdgeS002G019082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 5 0 q11EdgeS002G019082F04LogH6 q11EdgeS002G019082F04LogH5 q11EdgeS002G019082F04LogH6_exact hBridge32
theorem q11EdgeS002G019082F04LogH4_exact : hsum (q11EdgeS002G019082F04LogY ^ 2) 4 2 = q11EdgeS002G019082F04LogH4 := by
  have hBridge1 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt2 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge6 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge8 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogH4 = N3.frac (1522262797544179529334908) (13459992698352734214358425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40379978095058202643075275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80124159848293849885249 : Int) * (1 : Int) * (40379978095058202643075275 : Int) = (80124159848293849885249 : Int) * 3670907099550745694825025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH5) = N3.frac (80124159848293849885249) (40379978095058202643075275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40379978095058202643075275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13459992698352734214358425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40379978095058202643075275 + (80124159848293849885249 : Int) * 9) * (13459992698352734214358425 : Int) = (1522262797544179529334908 : Int) * 9 * 40379978095058202643075275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH5)) = N3.frac (1522262797544179529334908) (13459992698352734214358425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13459992698352734214358425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13459992698352734214358425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1522262797544179529334908 : Int) * 13459992698352734214358425 = (1522262797544179529334908 : Int) * 13459992698352734214358425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH5)) = q11EdgeS002G019082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 4 1 q11EdgeS002G019082F04LogH5 q11EdgeS002G019082F04LogH4 q11EdgeS002G019082F04LogH5_exact hBridge32
theorem q11EdgeS002G019082F04LogH3_exact : hsum (q11EdgeS002G019082F04LogY ^ 2) 3 3 = q11EdgeS002G019082F04LogH3 := by
  have hBridge1 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt2 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge6 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge8 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogH3 = N3.frac (50264172950335036398934287068746453397388639390269) (345872679293989754651797988604213405606011067099375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F04LogH4 = N3.frac (1522262797544179529334908) (13459992698352734214358425) := rfl
  have hInt19 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13459992698352734214358425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49410382756284250664542569800601915086573009585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80124159848293849885249 : Int) * (1522262797544179529334908 : Int) * (49410382756284250664542569800601915086573009585625 : Int) = (121970027721540819198816752592076901545089972092 : Int) * 3670907099550745694825025 * 13459992698352734214358425 := rfl
  have hBridge23 : ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH4) = N3.frac (121970027721540819198816752592076901545089972092) (49410382756284250664542569800601915086573009585625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49410382756284250664542569800601915086573009585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345872679293989754651797988604213405606011067099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49410382756284250664542569800601915086573009585625 + (121970027721540819198816752592076901545089972092 : Int) * 7) * (345872679293989754651797988604213405606011067099375 : Int) = (50264172950335036398934287068746453397388639390269 : Int) * 7 * 49410382756284250664542569800601915086573009585625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH4)) = N3.frac (50264172950335036398934287068746453397388639390269) (345872679293989754651797988604213405606011067099375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345872679293989754651797988604213405606011067099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345872679293989754651797988604213405606011067099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50264172950335036398934287068746453397388639390269 : Int) * 345872679293989754651797988604213405606011067099375 = (50264172950335036398934287068746453397388639390269 : Int) * 345872679293989754651797988604213405606011067099375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH4)) = q11EdgeS002G019082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 3 2 q11EdgeS002G019082F04LogH4 q11EdgeS002G019082F04LogH3 q11EdgeS002G019082F04LogH4_exact hBridge32
theorem q11EdgeS002G019082F04LogH2_exact : hsum (q11EdgeS002G019082F04LogY ^ 2) 2 4 = q11EdgeS002G019082F04LogH2 := by
  have hBridge1 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt2 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge6 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge8 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogH2 = N3.frac (257960669420303969835699687788215331448097225224277890318510225181959613856) (1269666473960945187463314934170246200863303662230438246644550131974911859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F04LogH3 = N3.frac (50264172950335036398934287068746453397388639390269) (345872679293989754651797988604213405606011067099375) := rfl
  have hInt19 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345872679293989754651797988604213405606011067099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80124159848293849885249 : Int) * (50264172950335036398934287068746453397388639390269 : Int) * (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) = (4027374628114932343036700954166091275436492778190240989600198786977241981 : Int) * 3670907099550745694825025 * 345872679293989754651797988604213405606011067099375 := rfl
  have hBridge23 : ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH3) = N3.frac (4027374628114932343036700954166091275436492778190240989600198786977241981) (1269666473960945187463314934170246200863303662230438246644550131974911859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1269666473960945187463314934170246200863303662230438246644550131974911859375 + (4027374628114932343036700954166091275436492778190240989600198786977241981 : Int) * 5) * (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) = (257960669420303969835699687788215331448097225224277890318510225181959613856 : Int) * 5 * 1269666473960945187463314934170246200863303662230438246644550131974911859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH3)) = N3.frac (257960669420303969835699687788215331448097225224277890318510225181959613856) (1269666473960945187463314934170246200863303662230438246644550131974911859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (257960669420303969835699687788215331448097225224277890318510225181959613856 : Int) * 1269666473960945187463314934170246200863303662230438246644550131974911859375 = (257960669420303969835699687788215331448097225224277890318510225181959613856 : Int) * 1269666473960945187463314934170246200863303662230438246644550131974911859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH3)) = q11EdgeS002G019082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 2 3 q11EdgeS002G019082F04LogH3 q11EdgeS002G019082F04LogH2 q11EdgeS002G019082F04LogH3_exact hBridge32
theorem q11EdgeS002G019082F04LogH1_exact : hsum (q11EdgeS002G019082F04LogY ^ 2) 1 5 = q11EdgeS002G019082F04LogH1 := by
  have hBridge1 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt2 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge6 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge8 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogH1 = N3.frac (1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269) (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F04LogH2 = N3.frac (257960669420303969835699687788215331448097225224277890318510225181959613856) (1269666473960945187463314934170246200863303662230438246644550131974911859375) := rfl
  have hInt19 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1269666473960945187463314934170246200863303662230438246644550131974911859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80124159848293849885249 : Int) * (257960669420303969835699687788215331448097225224277890318510225181959613856 : Int) * (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) = (20668881911205322488972483626153578298231835591075825204884074282060789024208851636564537950410144 : Int) * 3670907099550745694825025 * 1269666473960945187463314934170246200863303662230438246644550131974911859375 := rfl
  have hBridge23 : ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH2) = N3.frac (20668881911205322488972483626153578298231835591075825204884074282060789024208851636564537950410144) (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 + (20668881911205322488972483626153578298231835591075825204884074282060789024208851636564537950410144 : Int) * 3) * (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) = (1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269 : Int) * 3 * 4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH2)) = N3.frac (1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269) (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269 : Int) * 4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 = (1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269 : Int) * 4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH2)) = q11EdgeS002G019082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 1 4 q11EdgeS002G019082F04LogH2 q11EdgeS002G019082F04LogH1 q11EdgeS002G019082F04LogH2_exact hBridge32
theorem q11EdgeS002G019082F04LogH0_exact : hsum (q11EdgeS002G019082F04LogY ^ 2) 0 6 = q11EdgeS002G019082F04LogH0 := by
  have hBridge1 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt2 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge6 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge8 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F04LogH0 = N3.frac (17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356) (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F04LogH1 = N3.frac (1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269) (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375) := rfl
  have hInt19 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80124159848293849885249 : Int) * (1574278106352803883091182104547269158156218270218924118519445211992778816580612717749203350627363269 : Int) * (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) = (126137710639081404052694763742978187172814203001419655597954153388322833972732506708587727105992759078262840120755087518981 : Int) * 3670907099550745694825025 * 4660827673324795681806628862763346739573959303883544879943683413132154082669211598337916438030859375 := rfl
  have hBridge23 : ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH1) = N3.frac (126137710639081404052694763742978187172814203001419655597954153388322833972732506708587727105992759078262840120755087518981) (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 + (126137710639081404052694763742978187172814203001419655597954153388322833972732506708587727105992759078262840120755087518981 : Int) * 1) * (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) = (17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356 : Int) * 1 * 17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH1)) = N3.frac (17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356) (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356 : Int) * 17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 = (17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356 : Int) * 17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F04LogY ^ 2) * q11EdgeS002G019082F04LogH1)) = q11EdgeS002G019082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 0 5 q11EdgeS002G019082F04LogH1 q11EdgeS002G019082F04LogH0 q11EdgeS002G019082F04LogH1_exact hBridge32
theorem q11EdgeS002G019082F04LogP0_exact : (q11EdgeS002G019082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F04LogP0 := by
  have hBridge1 : q11EdgeS002G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082F04LogP1_exact : (q11EdgeS002G019082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F04LogP1 := by
  have hBridge1 : q11EdgeS002G019082F04LogP1 = N3.frac (80124159848293849885249) (3670907099550745694825025) := rfl
  have hBridge2 : q11EdgeS002G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt4 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge8 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge10 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80124159848293849885249 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1 * 3670907099550745694825025 := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogP0 * (q11EdgeS002G019082F04LogY ^ 2)) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80124159848293849885249 : Int) * 3670907099550745694825025 = (80124159848293849885249 : Int) * 3670907099550745694825025 := rfl
  have hBridge19 : (q11EdgeS002G019082F04LogP0 * (q11EdgeS002G019082F04LogY ^ 2)) = q11EdgeS002G019082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 0 q11EdgeS002G019082F04LogP0 q11EdgeS002G019082F04LogP1 q11EdgeS002G019082F04LogP0_exact hBridge19
theorem q11EdgeS002G019082F04LogP2_exact : (q11EdgeS002G019082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F04LogP2 := by
  have hBridge1 : q11EdgeS002G019082F04LogP2 = N3.frac (6419880991394944333458101014319364850467792001) (13475558933532068363057064491073249569065366250625) := rfl
  have hBridge2 : q11EdgeS002G019082F04LogP1 = N3.frac (80124159848293849885249) (3670907099550745694825025) := rfl
  have hBridge3 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt4 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge8 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge10 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge9.trans hBridge8
  have hInt11 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13475558933532068363057064491073249569065366250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80124159848293849885249 : Int) * (80124159848293849885249 : Int) * (13475558933532068363057064491073249569065366250625 : Int) = (6419880991394944333458101014319364850467792001 : Int) * 3670907099550745694825025 * 3670907099550745694825025 := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogP1 * (q11EdgeS002G019082F04LogY ^ 2)) = N3.frac (6419880991394944333458101014319364850467792001) (13475558933532068363057064491073249569065366250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13475558933532068363057064491073249569065366250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13475558933532068363057064491073249569065366250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6419880991394944333458101014319364850467792001 : Int) * 13475558933532068363057064491073249569065366250625 = (6419880991394944333458101014319364850467792001 : Int) * 13475558933532068363057064491073249569065366250625 := rfl
  have hBridge19 : (q11EdgeS002G019082F04LogP1 * (q11EdgeS002G019082F04LogY ^ 2)) = q11EdgeS002G019082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 1 q11EdgeS002G019082F04LogP1 q11EdgeS002G019082F04LogP2 q11EdgeS002G019082F04LogP1_exact hBridge19
theorem q11EdgeS002G019082F04LogP3_exact : (q11EdgeS002G019082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F04LogP3 := by
  have hBridge1 : q11EdgeS002G019082F04LogP3 = N3.frac (514387570761551713565692341030681131975121179730888300571464250093249) (49467524959517344966103179253386215618050792034952139479657797349671890625) := rfl
  have hBridge2 : q11EdgeS002G019082F04LogP2 = N3.frac (6419880991394944333458101014319364850467792001) (13475558933532068363057064491073249569065366250625) := rfl
  have hBridge3 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt4 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge8 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge10 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge9.trans hBridge8
  have hInt11 : (13475558933532068363057064491073249569065366250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49467524959517344966103179253386215618050792034952139479657797349671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6419880991394944333458101014319364850467792001 : Int) * (80124159848293849885249 : Int) * (49467524959517344966103179253386215618050792034952139479657797349671890625 : Int) = (514387570761551713565692341030681131975121179730888300571464250093249 : Int) * 13475558933532068363057064491073249569065366250625 * 3670907099550745694825025 := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogP2 * (q11EdgeS002G019082F04LogY ^ 2)) = N3.frac (514387570761551713565692341030681131975121179730888300571464250093249) (49467524959517344966103179253386215618050792034952139479657797349671890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49467524959517344966103179253386215618050792034952139479657797349671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49467524959517344966103179253386215618050792034952139479657797349671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (514387570761551713565692341030681131975121179730888300571464250093249 : Int) * 49467524959517344966103179253386215618050792034952139479657797349671890625 = (514387570761551713565692341030681131975121179730888300571464250093249 : Int) * 49467524959517344966103179253386215618050792034952139479657797349671890625 := rfl
  have hBridge19 : (q11EdgeS002G019082F04LogP2 * (q11EdgeS002G019082F04LogY ^ 2)) = q11EdgeS002G019082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 2 q11EdgeS002G019082F04LogP2 q11EdgeS002G019082F04LogP3 q11EdgeS002G019082F04LogP2_exact hBridge19
theorem q11EdgeS002G019082F04LogP4_exact : (q11EdgeS002G019082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F04LogP4 := by
  have hBridge1 : q11EdgeS002G019082F04LogP4 = N3.frac (41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001) (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625) := rfl
  have hBridge2 : q11EdgeS002G019082F04LogP3 = N3.frac (514387570761551713565692341030681131975121179730888300571464250093249) (49467524959517344966103179253386215618050792034952139479657797349671890625) := rfl
  have hBridge3 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt4 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge8 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge10 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge9.trans hBridge8
  have hInt11 : (49467524959517344966103179253386215618050792034952139479657797349671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (514387570761551713565692341030681131975121179730888300571464250093249 : Int) * (80124159848293849885249 : Int) * (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 : Int) = (41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001 : Int) * 49467524959517344966103179253386215618050792034952139479657797349671890625 * 3670907099550745694825025 := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogP3 * (q11EdgeS002G019082F04LogY ^ 2)) = N3.frac (41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001) (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001 : Int) * 181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 = (41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001 : Int) * 181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 := rfl
  have hBridge19 : (q11EdgeS002G019082F04LogP3 * (q11EdgeS002G019082F04LogY ^ 2)) = q11EdgeS002G019082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 3 q11EdgeS002G019082F04LogP3 q11EdgeS002G019082F04LogP4 q11EdgeS002G019082F04LogP3_exact hBridge19
theorem q11EdgeS002G019082F04LogP5_exact : (q11EdgeS002G019082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F04LogP5 := by
  have hBridge1 : q11EdgeS002G019082F04LogP5 = N3.frac (3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249) (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625) := rfl
  have hBridge2 : q11EdgeS002G019082F04LogP4 = N3.frac (41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001) (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625) := rfl
  have hBridge3 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt4 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge8 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge10 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge9.trans hBridge8
  have hInt11 : (181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41214871943674133318897637020104082101727297188947230601407862353712693172679959056199584001 : Int) * (80124159848293849885249 : Int) * (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 : Int) = (3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249 : Int) * 181590688571095935654803721925844678165219193657800449867935717394759249974125127207970770312890625 * 3670907099550745694825025 := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogP4 * (q11EdgeS002G019082F04LogY ^ 2)) = N3.frac (3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249) (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249 : Int) * 666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 = (3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249 : Int) * 666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 := rfl
  have hBridge19 : (q11EdgeS002G019082F04LogP4 * (q11EdgeS002G019082F04LogY ^ 2)) = q11EdgeS002G019082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 4 q11EdgeS002G019082F04LogP4 q11EdgeS002G019082F04LogP5 q11EdgeS002G019082F04LogP4_exact hBridge19
theorem q11EdgeS002G019082F04LogP6_exact : (q11EdgeS002G019082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F04LogP6 := by
  have hBridge1 : q11EdgeS002G019082F04LogP6 = N3.frac (264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001) (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625) := rfl
  have hBridge2 : q11EdgeS002G019082F04LogP5 = N3.frac (3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249) (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625) := rfl
  have hBridge3 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hInt4 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge8 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge10 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge9.trans hBridge8
  have hInt11 : (666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3302306987741907695857417901415509462077648595703838004567783801056197385644872167902937435597693657948735386301249 : Int) * (80124159848293849885249 : Int) * (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 : Int) = (264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001 : Int) * 666602547887944526356109153530357825227510217383655745222044509983634797302189716115548225562983373825490504189111337890625 * 3670907099550745694825025 := rfl
  have hBridge15 : (q11EdgeS002G019082F04LogP5 * (q11EdgeS002G019082F04LogY ^ 2)) = N3.frac (264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001) (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001 : Int) * 2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 = (264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001 : Int) * 2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 := rfl
  have hBridge19 : (q11EdgeS002G019082F04LogP5 * (q11EdgeS002G019082F04LogY ^ 2)) = q11EdgeS002G019082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04LogY ^ 2) 5 q11EdgeS002G019082F04LogP5 q11EdgeS002G019082F04LogP6 q11EdgeS002G019082F04LogP5_exact hBridge19
def q11EdgeS002G019082F04LogPositive : QI := ⟨((4245463738843 : Rat) / 1099511627776), ((4245463738917 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F04LogPositive_exact : logPos q11EdgeS002G019082F04LogArgument q11EdgeS002G019082F04LogK = q11EdgeS002G019082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082F04LogArgument q11EdgeS002G019082F04LogK q11EdgeS002G019082F04LogDown q11EdgeS002G019082F04LogUp q11EdgeS002G019082F04LogY q11EdgeS002G019082F04LogH0 q11EdgeS002G019082F04LogP6 q11EdgeS002G019082F04LogPositive
    q11EdgeS002G019082F04LogDown_exact q11EdgeS002G019082F04LogUp_exact q11EdgeS002G019082F04LogY_exact q11EdgeS002G019082F04LogH0_exact q11EdgeS002G019082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F04LogDown = N3.frac (816449514719) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F04LogUp = N3.frac (25514047335) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G019082F04LogY = N3.frac (-283062113057) (1915961142495) := rfl
  have hBridge7 : q11EdgeS002G019082F04LogH0 = N3.frac (17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356) (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375) := rfl
  have hBridge8 : q11EdgeS002G019082F04LogP6 = N3.frac (264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001) (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816449514719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816449514718 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915961142495 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915961142494 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283062113057 : Int) * 1 < (0 : Int) * 1915961142495 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283062113056 rfl
  have hBridge16 : q11EdgeS002G019082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082F04LogY) = N3.frac (283062113057) (1915961142495) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283062113057) (1915961142495))
  have hInt18 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283062113057 : Int) * (17235603106429657580526163037688829034678909782515250449630429909634949298062268553674325516555899353932519114307946093378356 : Int) * (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 : Int) = (-4878746235117772137676693843320689876200225734551835104599958834948602311806564652366057802125565908183159983083049343397325685148794292 : Int) * 1915961142495 * 17109465395790576176473468273945850847506095579513830794032475756246626464089536046965737789449906594854256274187191005859375 := rfl
  have hBridge22 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0) = N3.frac (-4878746235117772137676693843320689876200225734551835104599958834948602311806564652366057802125565908183159983083049343397325685148794292) (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4878746235117772137676693843320689876200225734551835104599958834948602311806564652366057802125565908183159983083049343397325685148794292 : Int) * (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 : Int) = (-9757492470235544275353387686641379752400451469103670209199917669897204623613129304732115604251131816366319966166098686794651370297588584 : Int) * 1 * 32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) = N3.frac (-9757492470235544275353387686641379752400451469103670209199917669897204623613129304732115604251131816366319966166098686794651370297588584) (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4688425939374222669710431689010152468709425586944195796638359808034634898610419992263894428444481814774326654154468441880331468984331681957628409998167724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283062113057 : Int) * (264594572953970371320746049775609037848862396120247433102061782218962918966232042789353293524976364096040718490572595308039439705195376001 : Int) * (4688425939374222669710431689010152468709425586944195796638359808034634898610419992263894428444481814774326654154468441880331468984331681957628409998167724609375 : Int) = (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057 : Int) * 1915961142495 * 2447036025620471501727511703186219512395646972003334369031117487749254020191678424065352787061968600811347872707979609374500332295337343261962890625 := rfl
  have hBridge32 : ((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) = N3.frac (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057) (4688425939374222669710431689010152468709425586944195796638359808034634898610419992263894428444481814774326654154468441880331468984331681957628409998167724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915961142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283062113057 : Int) * (-283062113057 : Int) * (3670907099550745694825025 : Int) = (80124159848293849885249 : Int) * 1915961142495 * 1915961142495 := rfl
  have hBridge37 : (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) = N3.frac (80124159848293849885249) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082F04LogY ^ 2) = (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogY) := pow_two q11EdgeS002G019082F04LogY
  have hBridge39 : (q11EdgeS002G019082F04LogY ^ 2) = N3.frac (80124159848293849885249) (3670907099550745694825025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3670907099550745694825025 - (80124159848293849885249 : Int) * 1) * (3670907099550745694825025 : Int) = (3590782939702451844939776 : Int) * 1 * 3670907099550745694825025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2)) = N3.frac (3590782939702451844939776) (3670907099550745694825025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4688425939374222669710431689010152468709425586944195796638359808034634898610419992263894428444481814774326654154468441880331468984331681957628409998167724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3670907099550745694825025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4586092597991303673508614357320086435024348729638362772075555587323625043851199547175906515052651776083195238662389887064442390085049412093737749708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3590782939702451844939776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057 : Int) * 3670907099550745694825025 * (4586092597991303673508614357320086435024348729638362772075555587323625043851199547175906515052651776083195238662389887064442390085049412093737749708800000000000 : Int) = (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057 : Int) * 4688425939374222669710431689010152468709425586944195796638359808034634898610419992263894428444481814774326654154468441880331468984331681957628409998167724609375 * (3590782939702451844939776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))) = N3.frac (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057) (4586092597991303673508614357320086435024348729638362772075555587323625043851199547175906515052651776083195238662389887064442390085049412093737749708800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4586092597991303673508614357320086435024348729638362772075555587323625043851199547175906515052651776083195238662389887064442390085049412093737749708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057 : Int) * (2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 : Int) = (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057 : Int) * 1 * 4586092597991303673508614357320086435024348729638362772075555587323625043851199547175906515052651776083195238662389887064442390085049412093737749708800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2)))) = N3.frac (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057) (2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G019082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G019082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G019082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25514047335 : Int) * 1099511627776 - (816449514719 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082F04LogUp - q11EdgeS002G019082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816449514719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816449514719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816449514719 : Int) = (1 : Int) * 1099511627776 * (816449514719 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082F04LogUp - q11EdgeS002G019082F04LogDown) / q11EdgeS002G019082F04LogDown) = N3.frac (1) (816449514719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35312913004533038286016330551364665549687485218215393344981778022391912837654236513254480165905418675840603337700402130396206403654880473121780672757760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9757492470235544275353387686641379752400451469103670209199917669897204623613129304732115604251131816366319966166098686794651370297588584 : Int) * 2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 - (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057 : Int) * 32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625) * (35312913004533038286016330551364665549687485218215393344981778022391912837654236513254480165905418675840603337700402130396206403654880473121780672757760000000000 : Int) = (-10511111250072487048332285034434324171382678383730325807173319331379538274636393434188947684204815568166177300551472680832413268250796172637492980913858424329033 : Int) * 32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 * 2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) = N3.frac (-10511111250072487048332285034434324171382678383730325807173319331379538274636393434188947684204815568166177300551472680832413268250796172637492980913858424329033) (35312913004533038286016330551364665549687485218215393344981778022391912837654236513254480165905418675840603337700402130396206403654880473121780672757760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35312913004533038286016330551364665549687485218215393344981778022391912837654236513254480165905418675840603337700402130396206403654880473121780672757760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10511111250072487048332285034434324171382678383730325807173319331379538274636393434188947684204815568166177300551472680832413268250796172637492980913858424329033 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 35312913004533038286016330551364665549687485218215393344981778022391912837654236513254480165905418675840603337700402130396206403654880473121780672757760000000000) * (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 : Int) = (6657771741632408651015935750942303887815650896239192244131513346724177493582465704151175846153608288674790411328380771458594282861197023409973072056414431774799466568699 : Int) * 35312913004533038286016330551364665549687485218215393344981778022391912837654236513254480165905418675840603337700402130396206403654880473121780672757760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) + ((q11EdgeS002G019082F04LogK : Rat) * L2.lo)) = N3.frac (6657771741632408651015935750942303887815650896239192244131513346724177493582465704151175846153608288674790411328380771458594282861197023409973072056414431774799466568699) (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9757492470235544275353387686641379752400451469103670209199917669897204623613129304732115604251131816366319966166098686794651370297588584 : Int) * 2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 + (74896698923765395703821288751169594952605679649425397075549856418262994097710304061335983607682165627006273463453970361750167622846948271868686545057 : Int) * 32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625) * (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 : Int) = (-52555556238828343607401554233783142389233274295950354369855085507263013484769466079897351595578336365247832996198397290790154905544455049269034870701514393706387 : Int) * 32781070867197579694830435014204428031552642908001988364788575278071675573126489574518960953195038797047995939105212457081116364306640625 * 2293046298995651836754307178660043217512174364819181386037777793661812521925599773587953257526325888041597619331194943532221195042524706046868874854400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) = N3.frac (-52555556238828343607401554233783142389233274295950354369855085507263013484769466079897351595578336365247832996198397290790154905544455049269034870701514393706387) (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816449514719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52555556238828343607401554233783142389233274295950354369855085507263013484769466079897351595578336365247832996198397290790154905544455049269034870701514393706387 : Int) * 816449514719 + (1 : Int) * 176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000) * (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 : Int) = (-52555556238612084595864957297141119407624629717870757430500612736606133691452983080810503089936592146788891026263899001278529646014785624520694477946314393706387 : Int) * 176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 * 816449514719 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) + ((q11EdgeS002G019082F04LogUp - q11EdgeS002G019082F04LogDown) / q11EdgeS002G019082F04LogDown)) = N3.frac (-52555556238612084595864957297141119407624629717870757430500612736606133691452983080810503089936592146788891026263899001278529646014785624520694477946314393706387) (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52555556238612084595864957297141119407624629717870757430500612736606133691452983080810503089936592146788891026263899001278529646014785624520694477946314393706387 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000) * (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 : Int) = (6657771741747158169051637462516195417091717811447413060262925538880798777587137944686390618772916030759161796889617362895691497659734204099217765598725214412811492156421 : Int) * 176564565022665191430081652756823327748437426091076966724908890111959564188271182566272400829527093379203016688502010651981032018274402365608903363788800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) + ((q11EdgeS002G019082F04LogUp - q11EdgeS002G019082F04LogDown) / q11EdgeS002G019082F04LogDown)) + ((q11EdgeS002G019082F04LogK : Rat) * L2.hi)) = N3.frac (6657771741747158169051637462516195417091717811447413060262925538880798777587137944686390618772916030759161796889617362895691497659734204099217765598725214412811492156421) (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245463738843 : Int) * 1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 ≤ (6657771741632408651015935750942303887815650896239192244131513346724177493582465704151175846153608288674790411328380771458594282861197023409973072056414431774799466568699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255836230691228812530441301035470053463226613419024903394831779512543791470324135974750660868276583505012654082287465699514672078491009233010779951858142926730820583424 rfl
  have hInt115 : (6657771741632408651015935750942303887815650896239192244131513346724177493582465704151175846153608288674790411328380771458594282861197023409973072056414431774799466568699 : Int) * 1099511627776 < ((4245463738843 : Int)+1) * 1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468427099608235947528949839167882756580107625751648599778106600487061327555761631274003253482573937776266805766364982073737593724969951368638666960141857073269179416575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) + ((q11EdgeS002G019082F04LogK : Rat) * L2.lo))) = N3.frac (4245463738843) 1099511627776 := root129_rdn_cert (4245463738843 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245463738917 : Int)-1) * 1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 < (6657771741747158169051637462516195417091717811447413060262925538880798777587137944686390618772916030759161796889617362895691497659734204099217765598725214412811492156421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553042480776160303193622323377007739989666675456077695509497951885737282801067219232485578722549798123360063587280533747630711715107497989005302172979769545910120349695 rfl
  have hInt119 : (6657771741747158169051637462516195417091717811447413060262925538880798777587137944686390618772916030759161796889617362895691497659734204099217765598725214412811492156421 : Int) * 1099511627776 ≤ (4245463738917 : Int) * 1724263330299464760059391140203352810043334239170673503172938379999605119026085767248753914350850521281279459848652447773252265803460960601649446912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1171220849523304456865768816826345070053667563714595807663440428113867836225018548016268335628300723157919396261371914025621554088353462612644144739020230454089879650304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) + ((q11EdgeS002G019082F04LogUp - q11EdgeS002G019082F04LogDown) / q11EdgeS002G019082F04LogDown)) + ((q11EdgeS002G019082F04LogK : Rat) * L2.hi))) = N3.frac (4245463738917) 1099511627776 := root129_rup_cert (4245463738917 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082F04LogPositive.lo = N3.frac (4245463738843) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G019082F04LogPositive.hi = N3.frac (4245463738917) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245463738843 : Int) * 1099511627776 = (4245463738843 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) + ((q11EdgeS002G019082F04LogK : Rat) * L2.lo))) = q11EdgeS002G019082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245463738917 : Int) * 1099511627776 = (4245463738917 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082F04LogY * q11EdgeS002G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F04LogY) * q11EdgeS002G019082F04LogP6) / ((1 : Rat) - (q11EdgeS002G019082F04LogY ^ 2))))) + ((q11EdgeS002G019082F04LogUp - q11EdgeS002G019082F04LogDown) / q11EdgeS002G019082F04LogDown)) + ((q11EdgeS002G019082F04LogK : Rat) * L2.hi))) = q11EdgeS002G019082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082F04LogValue : QI := ⟨((4245463738843 : Rat) / 1099511627776), ((4245463738917 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F04LogValue_exact : logI q11EdgeS002G019082F04LogArgument = q11EdgeS002G019082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082F04LogArgument q11EdgeS002G019082F04LogK q11EdgeS002G019082F04LogPositive q11EdgeS002G019082F04LogValue q11EdgeS002G019082F04LogK_exact q11EdgeS002G019082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F04LogArgument = N3.frac (75126497683346723502725872493863108705234841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (75126497683346723502725872493863108705234841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75126497683346723502725872493863108705234840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F04LogPositive.lo = N3.frac (4245463738843) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082F04LogPositive.hi = N3.frac (4245463738917) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082F04LogValue.lo = N3.frac (4245463738843) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082F04LogValue.hi = N3.frac (4245463738917) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245463738843 : Int) * 1099511627776 = (4245463738843 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082F04LogPositive.lo = q11EdgeS002G019082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4245463738917 : Int) * 1099511627776 = (4245463738917 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082F04LogPositive.hi = q11EdgeS002G019082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082F04AtanMagnitude : Rat := ((8664790243235544833221 : Rat) / 218878331675000000000)
def q11EdgeS002G019082F04AtanReduced : Rat := ((218878331675000000000 : Rat) / 8664790243235544833221)
def q11EdgeS002G019082F04AtanRatio : Rat := ((218878331675000000000 : Rat) / 8664790243235544833221)
def q11EdgeS002G019082F04AtanDown : Rat := ((27774390837 : Rat) / 1099511627776)
def q11EdgeS002G019082F04AtanUp : Rat := ((13887195419 : Rat) / 549755813888)
def q11EdgeS002G019082F04AtanIndex : Nat := 0
theorem q11EdgeS002G019082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082F04AtanArgument = q11EdgeS002G019082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082F04AtanArgument = N3.frac (8664790243235544833221) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (8664790243235544833221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8664790243235544833221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082F04AtanMagnitude = N3.frac (8664790243235544833221) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8664790243235544833221 : Int) * 218878331675000000000 = (8664790243235544833221 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082F04AtanArgument = q11EdgeS002G019082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082F04AtanMagnitude = q11EdgeS002G019082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G019082F04AtanMagnitude = N3.frac (8664790243235544833221) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (8664790243235544833221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8445911911560544833220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (8664790243235544833221 : Int) = (218878331675000000000 : Int) * 1 * (8664790243235544833221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082F04AtanMagnitude) = N3.frac (218878331675000000000) (8664790243235544833221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082F04AtanReduced = N3.frac (218878331675000000000) (8664790243235544833221) := rfl
  have hInt14 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 8664790243235544833221 = (218878331675000000000 : Int) * 8664790243235544833221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082F04AtanMagnitude) = q11EdgeS002G019082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082F04AtanIndex_exact : atIdx q11EdgeS002G019082F04AtanReduced = q11EdgeS002G019082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G019082F04AtanReduced = N3.frac (218878331675000000000) (8664790243235544833221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8664790243235544833221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8664790243235544833220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 8664790243235544833221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6913763589835544833220 rfl
  have hBridge13 : q11EdgeS002G019082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082F04AtanIndex]
theorem q11EdgeS002G019082F04AtanRatio_exact : (q11EdgeS002G019082F04AtanReduced - (q11EdgeS002G019082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082F04AtanReduced * ((q11EdgeS002G019082F04AtanIndex : Rat) / 4)) = q11EdgeS002G019082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G019082F04AtanReduced = N3.frac (218878331675000000000) (8664790243235544833221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 8664790243235544833221) * (8664790243235544833221 : Int) = (218878331675000000000 : Int) * 8664790243235544833221 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082F04AtanReduced - ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (8664790243235544833221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8664790243235544833221 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082F04AtanReduced * ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082F04AtanReduced * ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (8664790243235544833221 : Int) = (218878331675000000000 : Int) * 8664790243235544833221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F04AtanReduced - ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F04AtanReduced * ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (8664790243235544833221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082F04AtanRatio = N3.frac (218878331675000000000) (8664790243235544833221) := rfl
  have hInt35 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8664790243235544833221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 8664790243235544833221 = (218878331675000000000 : Int) * 8664790243235544833221 := rfl
  have hBridge38 : ((q11EdgeS002G019082F04AtanReduced - ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F04AtanReduced * ((q11EdgeS002G019082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082F04AtanDown_exact : rdn q11EdgeS002G019082F04AtanRatio = q11EdgeS002G019082F04AtanDown := by
  have hBridge1 : q11EdgeS002G019082F04AtanRatio = N3.frac (218878331675000000000) (8664790243235544833221) := rfl
  have hInt2 : 0 < (8664790243235544833221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27774390837 : Int) * 8664790243235544833221 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8626152956283964404023 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((27774390837 : Int)+1) * 8664790243235544833221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38637286951580429197 rfl
  have hBridge5 : (rdn q11EdgeS002G019082F04AtanRatio) = N3.frac (27774390837) 1099511627776 := root129_rdn_cert (27774390837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27774390837 : Int) * 1099511627776 = (27774390837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082F04AtanRatio) = q11EdgeS002G019082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082F04AtanUp_exact : rup q11EdgeS002G019082F04AtanRatio = q11EdgeS002G019082F04AtanUp := by
  have hBridge1 : q11EdgeS002G019082F04AtanRatio = N3.frac (218878331675000000000) (8664790243235544833221) := rfl
  have hInt2 : 0 < (8664790243235544833221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27774390838 : Int)-1) * 8664790243235544833221 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8626152956283964404022 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (27774390838 : Int) * 8664790243235544833221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38637286951580429198 rfl
  have hBridge5 : (rup q11EdgeS002G019082F04AtanRatio) = N3.frac (27774390838) 1099511627776 := root129_rup_cert (27774390838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F04AtanUp = N3.frac (13887195419) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27774390838 : Int) * 549755813888 = (13887195419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082F04AtanRatio) = q11EdgeS002G019082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082F04AtanH0 : Rat := ((993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G019082F04AtanH1 : Rat := ((822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G019082F04AtanH2 : Rat := ((135985246267426906505110310313132085452584648446218449507825890692847683557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G019082F04AtanH3 : Rat := ((16068543387710758562851243114469663931025499775831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G019082F04AtanH4 : Rat := ((13291241264683623055722815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F04AtanP1 : Rat := ((771416786366429560569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082F04AtanP2 : Rat := ((595083858287909623953331245326790439603761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082F04AtanP3 : Rat := ((459057677578995021462691195454175405403453779719302477709700009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082F04AtanP4 : Rat := ((354124798394824903637847090406970459894998132228851296174099553041309365846685345121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082F04AtanP5 : Rat := ((273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082F04AtanP6 : Rat := ((210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082F04AtanH6_exact : hsum (-q11EdgeS002G019082F04AtanDown ^ 2) 6 0 = q11EdgeS002G019082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge8 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (-771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082F04AtanH5_exact : hsum (-q11EdgeS002G019082F04AtanDown ^ 2) 5 1 = q11EdgeS002G019082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge8 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (-771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-771416786366429560569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH6)) = q11EdgeS002G019082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F04AtanDown ^ 2) 5 0 q11EdgeS002G019082F04AtanH6 q11EdgeS002G019082F04AtanH5 q11EdgeS002G019082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2859bc51bff9843d : q11EdgeS002G019082F04AtanH4 = N3.frac (13291241264683623055722815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanH4_exact : hsum (-q11EdgeS002G019082F04AtanDown ^ 2) 4 2 = q11EdgeS002G019082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge8 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (-771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F04AtanH4 = N3.frac (13291241264683623055722815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2859bc51bff9843d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-771416786366429560569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-771416786366429560569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH5) = N3.frac (-771416786366429560569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-771416786366429560569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291241264683623055722815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH5)) = N3.frac (13291241264683623055722815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291241264683623055722815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291241264683623055722815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH5)) = q11EdgeS002G019082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F04AtanDown ^ 2) 4 1 q11EdgeS002G019082F04AtanH5 q11EdgeS002G019082F04AtanH4 q11EdgeS002G019082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_49ab4cfc7ff270d3 : q11EdgeS002G019082F04AtanH3 = N3.frac (16068543387710758562851243114469663931025499775831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanH3_exact : hsum (-q11EdgeS002G019082F04AtanDown ^ 2) 3 3 = q11EdgeS002G019082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge8 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (-771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F04AtanH3 = N3.frac (16068543387710758562851243114469663931025499775831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49ab4cfc7ff270d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F04AtanH4 = N3.frac (13291241264683623055722815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2859bc51bff9843d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-771416786366429560569 : Int) * (13291241264683623055722815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1139231847024791055612863629921326455679742415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH4) = N3.frac (-1139231847024791055612863629921326455679742415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1139231847024791055612863629921326455679742415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068543387710758562851243114469663931025499775831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH4)) = N3.frac (16068543387710758562851243114469663931025499775831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068543387710758562851243114469663931025499775831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068543387710758562851243114469663931025499775831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH4)) = q11EdgeS002G019082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F04AtanDown ^ 2) 3 2 q11EdgeS002G019082F04AtanH4 q11EdgeS002G019082F04AtanH3 q11EdgeS002G019082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2935b7517329777 : q11EdgeS002G019082F04AtanH2 = N3.frac (135985246267426906505110310313132085452584648446218449507825890692847683557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanH2_exact : hsum (-q11EdgeS002G019082F04AtanDown ^ 2) 2 4 = q11EdgeS002G019082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge8 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (-771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F04AtanH2 = N3.frac (135985246267426906505110310313132085452584648446218449507825890692847683557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2935b7517329777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F04AtanH3 = N3.frac (16068543387710758562851243114469663931025499775831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49ab4cfc7ff270d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-771416786366429560569 : Int) * (16068543387710758562851243114469663931025499775831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12395544101737374560719448814528053226322322640842053507557361336807839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH3) = N3.frac (-12395544101737374560719448814528053226322322640842053507557361336807839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12395544101737374560719448814528053226322322640842053507557361336807839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135985246267426906505110310313132085452584648446218449507825890692847683557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH3)) = N3.frac (135985246267426906505110310313132085452584648446218449507825890692847683557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135985246267426906505110310313132085452584648446218449507825890692847683557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135985246267426906505110310313132085452584648446218449507825890692847683557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH3)) = q11EdgeS002G019082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F04AtanDown ^ 2) 2 3 q11EdgeS002G019082F04AtanH3 q11EdgeS002G019082F04AtanH2 q11EdgeS002G019082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20d28efa1777e2f8 : q11EdgeS002G019082F04AtanH1 = N3.frac (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanH1_exact : hsum (-q11EdgeS002G019082F04AtanDown ^ 2) 1 5 = q11EdgeS002G019082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge8 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (-771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F04AtanH1 = N3.frac (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20d28efa1777e2f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F04AtanH2 = N3.frac (135985246267426906505110310313132085452584648446218449507825890692847683557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2935b7517329777
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-771416786366429560569 : Int) * (135985246267426906505110310313132085452584648446218449507825890692847683557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-104901301668865974739735176966213625514222423759766880388653505528797028690227191439041076863933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH2) = N3.frac (-104901301668865974739735176966213625514222423759766880388653505528797028690227191439041076863933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-104901301668865974739735176966213625514222423759766880388653505528797028690227191439041076863933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH2)) = N3.frac (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH2)) = q11EdgeS002G019082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F04AtanDown ^ 2) 1 4 q11EdgeS002G019082F04AtanH2 q11EdgeS002G019082F04AtanH1 q11EdgeS002G019082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b0854f40eb633901 : q11EdgeS002G019082F04AtanH0 = N3.frac (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanH0_exact : hsum (-q11EdgeS002G019082F04AtanDown ^ 2) 0 6 = q11EdgeS002G019082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge8 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (-771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F04AtanH0 = N3.frac (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0854f40eb633901
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F04AtanH1 = N3.frac (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20d28efa1777e2f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-771416786366429560569 : Int) * (822040304924543783797864151344378923245498573836032015788445058494968203339475930184523280239989961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-211378563429523801972378194231516757011354026076416310110225651721915187148147896078205646404392584349991769423400482603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH1) = N3.frac (-211378563429523801972378194231516757011354026076416310110225651721915187148147896078205646404392584349991769423400482603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-211378563429523801972378194231516757011354026076416310110225651721915187148147896078205646404392584349991769423400482603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH1)) = N3.frac (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F04AtanDown ^ 2)) * q11EdgeS002G019082F04AtanH1)) = q11EdgeS002G019082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F04AtanDown ^ 2) 0 5 q11EdgeS002G019082F04AtanH1 q11EdgeS002G019082F04AtanH0 q11EdgeS002G019082F04AtanH1_exact hBridge33
theorem q11EdgeS002G019082F04AtanP0_exact : (q11EdgeS002G019082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4eb2e41050daecd4 : q11EdgeS002G019082F04AtanP1 = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanP1_exact : (q11EdgeS002G019082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G019082F04AtanP1 = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4eb2e41050daecd4
  have hBridge2 : q11EdgeS002G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge10 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (771416786366429560569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04AtanP0 * (q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (771416786366429560569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (771416786366429560569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F04AtanP0 * (q11EdgeS002G019082F04AtanDown ^ 2)) = q11EdgeS002G019082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04AtanDown ^ 2) 0 q11EdgeS002G019082F04AtanP0 q11EdgeS002G019082F04AtanP1 q11EdgeS002G019082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_db9c264b4d420976 : q11EdgeS002G019082F04AtanP2 = N3.frac (595083858287909623953331245326790439603761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanP2_exact : (q11EdgeS002G019082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G019082F04AtanP2 = N3.frac (595083858287909623953331245326790439603761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db9c264b4d420976
  have hBridge2 : q11EdgeS002G019082F04AtanP1 = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4eb2e41050daecd4
  have hBridge3 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge10 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (771416786366429560569 : Int) * (771416786366429560569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (595083858287909623953331245326790439603761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04AtanP1 * (q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (595083858287909623953331245326790439603761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (595083858287909623953331245326790439603761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (595083858287909623953331245326790439603761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F04AtanP1 * (q11EdgeS002G019082F04AtanDown ^ 2)) = q11EdgeS002G019082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04AtanDown ^ 2) 1 q11EdgeS002G019082F04AtanP1 q11EdgeS002G019082F04AtanP2 q11EdgeS002G019082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f5cf05337ce4c10d : q11EdgeS002G019082F04AtanP3 = N3.frac (459057677578995021462691195454175405403453779719302477709700009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanP3_exact : (q11EdgeS002G019082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G019082F04AtanP3 = N3.frac (459057677578995021462691195454175405403453779719302477709700009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5cf05337ce4c10d
  have hBridge2 : q11EdgeS002G019082F04AtanP2 = N3.frac (595083858287909623953331245326790439603761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db9c264b4d420976
  have hBridge3 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge10 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (595083858287909623953331245326790439603761 : Int) * (771416786366429560569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (459057677578995021462691195454175405403453779719302477709700009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04AtanP2 * (q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (459057677578995021462691195454175405403453779719302477709700009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (459057677578995021462691195454175405403453779719302477709700009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (459057677578995021462691195454175405403453779719302477709700009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F04AtanP2 * (q11EdgeS002G019082F04AtanDown ^ 2)) = q11EdgeS002G019082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04AtanDown ^ 2) 2 q11EdgeS002G019082F04AtanP2 q11EdgeS002G019082F04AtanP3 q11EdgeS002G019082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bae44b7ba0844a7c : q11EdgeS002G019082F04AtanP4 = N3.frac (354124798394824903637847090406970459894998132228851296174099553041309365846685345121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanP4_exact : (q11EdgeS002G019082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G019082F04AtanP4 = N3.frac (354124798394824903637847090406970459894998132228851296174099553041309365846685345121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bae44b7ba0844a7c
  have hBridge2 : q11EdgeS002G019082F04AtanP3 = N3.frac (459057677578995021462691195454175405403453779719302477709700009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5cf05337ce4c10d
  have hBridge3 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge10 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (459057677578995021462691195454175405403453779719302477709700009 : Int) * (771416786366429560569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (354124798394824903637847090406970459894998132228851296174099553041309365846685345121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04AtanP3 * (q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (354124798394824903637847090406970459894998132228851296174099553041309365846685345121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354124798394824903637847090406970459894998132228851296174099553041309365846685345121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (354124798394824903637847090406970459894998132228851296174099553041309365846685345121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F04AtanP3 * (q11EdgeS002G019082F04AtanDown ^ 2)) = q11EdgeS002G019082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04AtanDown ^ 2) 3 q11EdgeS002G019082F04AtanP3 q11EdgeS002G019082F04AtanP4 q11EdgeS002G019082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9a71bffe66d71aa : q11EdgeS002G019082F04AtanP5 = N3.frac (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanP5_exact : (q11EdgeS002G019082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G019082F04AtanP5 = N3.frac (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9a71bffe66d71aa
  have hBridge2 : q11EdgeS002G019082F04AtanP4 = N3.frac (354124798394824903637847090406970459894998132228851296174099553041309365846685345121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bae44b7ba0844a7c
  have hBridge3 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge10 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354124798394824903637847090406970459894998132228851296174099553041309365846685345121 : Int) * (771416786366429560569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04AtanP4 * (q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F04AtanP4 * (q11EdgeS002G019082F04AtanDown ^ 2)) = q11EdgeS002G019082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04AtanDown ^ 2) 4 q11EdgeS002G019082F04AtanP4 q11EdgeS002G019082F04AtanP5 q11EdgeS002G019082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd467db4f33f53c8 : q11EdgeS002G019082F04AtanP6 = N3.frac (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanP6_exact : (q11EdgeS002G019082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G019082F04AtanP6 = N3.frac (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd467db4f33f53c8
  have hBridge2 : q11EdgeS002G019082F04AtanP5 = N3.frac (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9a71bffe66d71aa
  have hBridge3 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27774390837 : Int) * (27774390837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (771416786366429560569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F04AtanDown ^ 2) = (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanDown) := pow_two q11EdgeS002G019082F04AtanDown
  have hBridge10 : (q11EdgeS002G019082F04AtanDown ^ 2) = N3.frac (771416786366429560569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (273177813950395580459469116444910663024182757633871486840251710651884766373334476118127568743900138133849 : Int) * (771416786366429560569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F04AtanP5 * (q11EdgeS002G019082F04AtanDown ^ 2)) = N3.frac (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F04AtanP5 * (q11EdgeS002G019082F04AtanDown ^ 2)) = q11EdgeS002G019082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F04AtanDown ^ 2) 5 q11EdgeS002G019082F04AtanP5 q11EdgeS002G019082F04AtanP6 q11EdgeS002G019082F04AtanP5_exact hBridge19
def q11EdgeS002G019082F04AtanSeries : QI := ⟨((433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Rat) / (5005 * 2 ^ 520)), ((433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G019082F04AtanShifted : QI := ⟨((433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Rat) / (5005 * 2 ^ 520)), ((433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G019082F04AtanPositive : QI := ⟨((506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423 : Rat) / (95462799072265625 * 2 ^ 520)), ((506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G019082F04AtanValue : QI := ⟨((849670170351 : Rat) / 549755813888), ((53104385647 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_355978b60ceff60a : q11EdgeS002G019082F04AtanSeries.lo = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd32e6f4248ef88e : q11EdgeS002G019082F04AtanSeries.hi = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanSeries_exact : atser q11EdgeS002G019082F04AtanRatio = q11EdgeS002G019082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082F04AtanRatio q11EdgeS002G019082F04AtanDown q11EdgeS002G019082F04AtanUp q11EdgeS002G019082F04AtanH0 q11EdgeS002G019082F04AtanP6 q11EdgeS002G019082F04AtanSeries
    q11EdgeS002G019082F04AtanDown_exact q11EdgeS002G019082F04AtanUp_exact q11EdgeS002G019082F04AtanH0_exact q11EdgeS002G019082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F04AtanDown = N3.frac (27774390837) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F04AtanUp = N3.frac (13887195419) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082F04AtanH0 = N3.frac (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0854f40eb633901
  have hBridge7 : q11EdgeS002G019082F04AtanP6 = N3.frac (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd467db4f33f53c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27774390837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27774390837 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27774390837 : Int) * (993954824500030283215556503026928054859925376213174636129693626616427419289335712036335255366448672518472729440084384467157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27606489769985584204364667433526873331159744687598975372401371806712601027985282852198860527709947087227882689795059868451390508240409 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanH0) = N3.frac (27606489769985584204364667433526873331159744687598975372401371806712601027985282852198860527709947087227882689795059868451390508240409) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27774390837 : Int) * (210733951344220548429691559585675681181179408918951831615474429175171011953599229143845905301636811614081500304918688774600081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5853007127259723033212739991292630155852282711931611827665199893090675222312063899103097067149751181596040402240146335531307248065857797 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanP6) = N3.frac (5853007127259723033212739991292630155852282711931611827665199893090675222312063899103097067149751181596040402240146335531307248065857797) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5853007127259723033212739991292630155852282711931611827665199893090675222312063899103097067149751181596040402240146335531307248065857797 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5853007127259723033212739991292630155852282711931611827665199893090675222312063899103097067149751181596040402240146335531307248065857797 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanP6) / (13 : Rat)) = N3.frac (5853007127259723033212739991292630155852282711931611827665199893090675222312063899103097067149751181596040402240146335531307248065857797) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27606489769985584204364667433526873331159744687598975372401371806712601027985282852198860527709947087227882689795059868451390508240409 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5853007127259723033212739991292630155852282711931611827665199893090675222312063899103097067149751181596040402240146335531307248065857797 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanH0) - ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanP6) / (13 : Rat))) = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27606489769985584204364667433526873331159744687598975372401371806712601027985282852198860527709947087227882689795059868451390508240409 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5853007127259723033212739991292630155852282711931611827665199893090675222312063899103097067149751181596040402240146335531307248065857797 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (433864577534215074344358145822794092029958779132703041734972019981728492767454993763964933699705407133697283619700886283678010582568230492671211258816841109637 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanH0) + ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanP6) / (13 : Rat))) = N3.frac (433864577534215074344358145822794092029958779132703041734972019981728492767454993763964933699705407133697283619700886283678010582568230492671211258816841109637) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13887195419 : Int) * 1099511627776 - (27774390837 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082F04AtanUp - q11EdgeS002G019082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((433864577534215074344358145822794092029958779132703041734972019981728492767454993763964933699705407133697283619700886283678010582568230492671211258816841109637 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanH0) + ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F04AtanUp - q11EdgeS002G019082F04AtanDown)) = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082F04AtanSeries.lo = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_355978b60ceff60a
  have hBridge52 : q11EdgeS002G019082F04AtanSeries.hi = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd32e6f4248ef88e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanH0) - ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanP6) / (13 : Rat))) = q11EdgeS002G019082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanH0) + ((q11EdgeS002G019082F04AtanDown * q11EdgeS002G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F04AtanUp - q11EdgeS002G019082F04AtanDown)) = q11EdgeS002G019082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f55e6ea4c7752c6 : q11EdgeS002G019082F04AtanShifted.lo = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de67504018cf4723 : q11EdgeS002G019082F04AtanShifted.hi = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanShifted_exact : atanS q11EdgeS002G019082F04AtanReduced = q11EdgeS002G019082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082F04AtanReduced q11EdgeS002G019082F04AtanRatio q11EdgeS002G019082F04AtanIndex q11EdgeS002G019082F04AtanSeries q11EdgeS002G019082F04AtanShifted
    q11EdgeS002G019082F04AtanIndex_exact q11EdgeS002G019082F04AtanRatio_exact q11EdgeS002G019082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F04AtanSeries.lo = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_355978b60ceff60a
  have hBridge5 : q11EdgeS002G019082F04AtanSeries.hi = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd32e6f4248ef88e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082F04AtanSeries.lo) = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082F04AtanSeries.hi) = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082F04AtanShifted.lo = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f55e6ea4c7752c6
  have hBridge17 : q11EdgeS002G019082F04AtanShifted.hi = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de67504018cf4723
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082F04AtanSeries.lo) = q11EdgeS002G019082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082F04AtanSeries.hi) = q11EdgeS002G019082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4707ef844c357bae : q11EdgeS002G019082F04AtanPositive.lo = N3.frac (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9ea70a93c25e6f4 : q11EdgeS002G019082F04AtanPositive.hi = N3.frac (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F04AtanPositive_exact : atanP q11EdgeS002G019082F04AtanMagnitude = q11EdgeS002G019082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082F04AtanMagnitude q11EdgeS002G019082F04AtanReduced q11EdgeS002G019082F04AtanShifted q11EdgeS002G019082F04AtanPositive
    q11EdgeS002G019082F04AtanReduced_exact q11EdgeS002G019082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F04AtanMagnitude = N3.frac (8664790243235544833221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (8664790243235544833221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8445911911560544833220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082F04AtanShifted.lo = N3.frac (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f55e6ea4c7752c6
  have hBridge24 : q11EdgeS002G019082F04AtanShifted.hi = N3.frac (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de67504018cf4723
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (433864577549839425838689686940858986165073576492974775439010200591778573350379979316757860628407539179530060935355820073940650730159947610946049126774823440517 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F04AtanShifted.hi) = N3.frac (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (433864577534215074339851330334804105294384969339407716514965762293541151660152789846285113778525117931387898877995577873849059472843317814312104677806130605947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F04AtanShifted.lo) = N3.frac (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082F04AtanPositive.lo = N3.frac (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4707ef844c357bae
  have hBridge46 : q11EdgeS002G019082F04AtanPositive.hi = N3.frac (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ea70a93c25e6f4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F04AtanShifted.hi) = q11EdgeS002G019082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F04AtanShifted.lo) = q11EdgeS002G019082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082F04AtanValue_exact : atanI q11EdgeS002G019082F04AtanArgument = q11EdgeS002G019082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082F04AtanArgument q11EdgeS002G019082F04AtanMagnitude q11EdgeS002G019082F04AtanPositive q11EdgeS002G019082F04AtanValue
    q11EdgeS002G019082F04AtanMagnitude_exact q11EdgeS002G019082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F04AtanArgument = N3.frac (8664790243235544833221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (8664790243235544833221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8664790243235544833221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F04AtanPositive.lo = N3.frac (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4707ef844c357bae
  have hBridge10 : q11EdgeS002G019082F04AtanPositive.hi = N3.frac (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ea70a93c25e6f4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699340340702 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 109308940342206668191015802937706066987225051848299580016604621829430971041989946203238001042687968405919550884923277845103893752851044338605295461251577848901416527748661248 rfl
  have hInt13 : (506421867210967562899875955235922388814813205368419361633059820820288456578806468936086008615489330169061376458394889158837083693033008338583793652686030124531503109254937423 : Int) * 1099511627776 < ((1699340340702 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218357459508197132997304485714736608149660816960611205410672844116992021978117976740577335199135037724884206196245485262918753627392083506032890150444959751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G019082F04AtanPositive.lo) = N3.frac (1699340340702) 1099511627776 := root129_rdn_cert (1699340340702 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699340340704 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109308942238086522668803401239866549020980966897591939417666629501583817819470410577532602930447167420285159510647655239383860892645204913022948599075496127319828135344603135 rfl
  have hInt17 : (506421867211265573756213199981719338867635311556279335379457378031044387109836654893108329476011516307220664665661442891122488114908056671424206428179940863291017584676701361 : Int) * 1099511627776 ≤ (1699340340704 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218357457612317278519516887412576126115904901911318846009610836444839175200637512366282733311375838710518597570521107868638786487597922931615237012621041472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G019082F04AtanPositive.hi) = N3.frac (1699340340704) 1099511627776 := root129_rup_cert (1699340340704 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082F04AtanValue.lo = N3.frac (849670170351) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082F04AtanValue.hi = N3.frac (53104385647) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699340340702 : Int) * 549755813888 = (849670170351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082F04AtanPositive.lo) = q11EdgeS002G019082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699340340704 : Int) * 34359738368 = (53104385647 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082F04AtanPositive.hi) = q11EdgeS002G019082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082F04 : EV := ⟨⟨((1836847917871 : Rat) / 274877906944), ((1836847917935 : Rat) / 274877906944)⟩, ⟨((4245463738843 : Rat) / 2199023255552), ((4245463738917 : Rat) / 2199023255552)⟩, ⟨((849670170351 : Rat) / 549755813888), ((53104385647 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G019082F04AtU_exact : edge q11EdgeS002G019082F04U q11EdgeS002G019082Y = q11EdgeS002G019082F04 := by
  refine q11Edge082_exact q11EdgeS002G019082F04U q11EdgeS002G019082Y q11EdgeS002G019082F04LogArgument q11EdgeS002G019082F04AtanArgument q11EdgeS002G019082F04LogValue q11EdgeS002G019082F04AtanValue q11EdgeS002G019082F04
    q11EdgeS002G019082F04LogArgument_exact q11EdgeS002G019082F04AtanArgument_exact q11EdgeS002G019082F04LogValue_exact q11EdgeS002G019082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F04U = N3.frac (8664790243235544833221) (1257308437913362645000) := rfl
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
  have hInt17 : 0 < (1257308437913362645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257308437913362644999 rfl
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (8664790243235544833221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8664790243235544833221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082F04LogValue.lo = N3.frac (4245463738843) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082F04LogValue.hi = N3.frac (4245463738917) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245463738843 : Int) * (2199023255552 : Int) = (4245463738843 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.lo) = N3.frac (4245463738843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4245463738917 : Int) * (2199023255552 : Int) = (4245463738917 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.hi) = N3.frac (4245463738917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082F04AtanValue.lo = N3.frac (849670170351) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082F04AtanValue.hi = N3.frac (53104385647) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245463738843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046440483291 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046440483291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8664790243235544833221 : Int) * (2046440483291 : Int) * (2764850494373242389331485655040000 : Int) = (17731977532982089812046481232210311 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.lo) - (1 : Rat))) = N3.frac (17731977532982089812046481232210311) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (849670170351 : Int) * (2160039448729095616665223168 : Int) = (581169966751374778649765625 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.lo) = N3.frac (581169966751374778649765625) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17731977532982089812046481232210311 : Int) * 2160039448729095616665223168 + (581169966751374778649765625 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (18475875090423849528718181232210311 : Int) * 2764850494373242389331485655040000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.lo)) = N3.frac (18475875090423849528718181232210311) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4245463738917 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046440483365 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.hi) - (1 : Rat)) = N3.frac (2046440483365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552970098874648477866297131008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8664790243235544833221 : Int) * (2046440483365 : Int) * (552970098874648477866297131008000 : Int) = (3546395506724656858009182309973733 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.hi) - (1 : Rat))) = N3.frac (3546395506724656858009182309973733) (552970098874648477866297131008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135002465545568476041576448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (53104385647 : Int) * (135002465545568476041576448 : Int) = (36323122922003673339765625 : Int) * 251461687582672529 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.hi) = N3.frac (36323122922003673339765625) (135002465545568476041576448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552970098874648477866297131008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135002465545568476041576448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552970098874648477866297131008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3546395506724656858009182309973733 : Int) * 135002465545568476041576448 + (36323122922003673339765625 : Int) * 552970098874648477866297131008000) * (552970098874648477866297131008000 : Int) = (3695175018213183904008862309973733 : Int) * 552970098874648477866297131008000 * 135002465545568476041576448 := rfl
  have hBridge77 : ((q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.hi)) = N3.frac (3695175018213183904008862309973733) (552970098874648477866297131008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7347391671484 : Int) * 2764850494373242389331485655040000 ≤ (18475875090423849528718181232210311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1596849178071629060418261101838336 rfl
  have hInt80 : (18475875090423849528718181232210311 : Int) * 1099511627776 < ((7347391671484 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168001316301613328913224553201663 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.lo))) = N3.frac (7347391671484) 1099511627776 := root129_rdn_cert (7347391671484 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552970098874648477866297131008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7347391671740 : Int)-1) * 552970098874648477866297131008000 < (3695175018213183904008862309973733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504678884402113246506036450295807 rfl
  have hInt84 : (3695175018213183904008862309973733 : Int) * 1099511627776 ≤ (7347391671740 : Int) * 552970098874648477866297131008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48291214472535231360260680712192 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.hi))) = N3.frac (7347391671740) 1099511627776 := root129_rup_cert (7347391671740 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082F04.g.lo = N3.frac (1836847917871) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7347391671484 : Int) * 274877906944 = (1836847917871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.lo))) = q11EdgeS002G019082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082F04.g.hi = N3.frac (1836847917935) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7347391671740 : Int) * 274877906944 = (1836847917935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F04AtanValue.hi))) = q11EdgeS002G019082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082F04.l.lo = N3.frac (4245463738843) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245463738843 : Int) * 2199023255552 = (4245463738843 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.lo) = q11EdgeS002G019082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082F04.l.hi = N3.frac (4245463738917) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4245463738917 : Int) * 2199023255552 = (4245463738917 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F04LogValue.hi) = q11EdgeS002G019082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082F04.a.lo = N3.frac (849670170351) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849670170351 : Int) * 549755813888 = (849670170351 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082F04AtanValue.lo = q11EdgeS002G019082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082F04.a.hi = N3.frac (53104385647) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53104385647 : Int) * 34359738368 = (53104385647 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G019082F04AtanValue.hi = q11EdgeS002G019082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082F04_exact : edge (q11EdgeS002G019082X + frequencyEdge 4) q11EdgeS002G019082Y = q11EdgeS002G019082F04 := by
  rw [q11EdgeS002G019082F04U_exact]
  exact q11EdgeS002G019082F04AtU_exact

end Li2Lean.P0.Q11Data
end
