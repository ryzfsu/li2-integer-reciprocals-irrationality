/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082P04U : Rat := ((8257764557955300398179 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082P04LogArgument : Rat := ((68896591300147076715056165934166955946516041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082P04AtanArgument : Rat := ((8257764557955300398179 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082P04U_exact : q11EdgeS002G015082X - pinnedEdge 4 = q11EdgeS002G015082P04U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (24 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (8257764557955300398179 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 4) = N3.frac (8257764557955300398179) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P04U = N3.frac (8257764557955300398179) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8257764557955300398179 : Int) * 5026922286208286605000 = (8257764557955300398179 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 4) = q11EdgeS002G015082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P04LogArgument_exact : q11EdgeS002G015082P04U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P04LogArgument := by
  have hBridge1 : q11EdgeS002G015082P04U = N3.frac (8257764557955300398179) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8257764557955300398179 : Int) * (8257764557955300398179 : Int) * (25269947671577546949142941369822426025000000 : Int) = (68190675494622697788653665934166955946516041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082P04U * q11EdgeS002G015082P04U) = N3.frac (68190675494622697788653665934166955946516041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04U ^ 2) = (q11EdgeS002G015082P04U * q11EdgeS002G015082P04U) := pow_two q11EdgeS002G015082P04U
  have hBridge8 : (q11EdgeS002G015082P04U ^ 2) = N3.frac (68190675494622697788653665934166955946516041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68190675494622697788653665934166955946516041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (68896591300147076715056165934166955946516041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P04U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (68896591300147076715056165934166955946516041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P04LogArgument = N3.frac (68896591300147076715056165934166955946516041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68896591300147076715056165934166955946516041 : Int) * 25269947671577546949142941369822426025000000 = (68896591300147076715056165934166955946516041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082P04U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P04AtanArgument_exact : q11EdgeS002G015082P04U / q11EdgeS002G015082Y = q11EdgeS002G015082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P04U = N3.frac (8257764557955300398179) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8257764557955300398179 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (8257764557955300398179 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P04U / q11EdgeS002G015082Y) = N3.frac (8257764557955300398179) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P04AtanArgument = N3.frac (8257764557955300398179) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8257764557955300398179 : Int) * 840187958450000000000 = (8257764557955300398179 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P04U / q11EdgeS002G015082Y) = q11EdgeS002G015082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P04LogK : Int := 2
def q11EdgeS002G015082P04LogDown : Rat := ((374716858505 : Rat) / 549755813888)
def q11EdgeS002G015082P04LogUp : Rat := ((749433717011 : Rat) / 1099511627776)
def q11EdgeS002G015082P04LogY : Rat := ((-175038955383 : Rat) / 924472672393)
theorem q11EdgeS002G015082P04LogK_exact : logRed q11EdgeS002G015082P04LogArgument = q11EdgeS002G015082P04LogK := by
  have hBridge1 : q11EdgeS002G015082P04LogArgument = N3.frac (68896591300147076715056165934166955946516041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5606934902582571234319013963681571863938439 : Int) * 68896591300147076715056165934166955946516041 + (15286881771593538115954991151000323245421558 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P04LogArgument.num = (68896591300147076715056165934166955946516041 : Int) ∧ q11EdgeS002G015082P04LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (-5606934902582571234319013963681571863938439) (15286881771593538115954991151000323245421558) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68896591300147076715056165934166955946516041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68896591300147076715056165934166955946516041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68896591300147076715056165934166955946516041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50539895343155093898285882739644852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68896591300147076715056165934166955946516041 : Int) * 1 * (50539895343155093898285882739644852050000000 : Int) = (68896591300147076715056165934166955946516041 : Int) * 25269947671577546949142941369822426025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P04LogArgument / pow2z (1 : Int)) = N3.frac (68896591300147076715056165934166955946516041) (50539895343155093898285882739644852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50539895343155093898285882739644852050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50539895343155093898285882739644852049999999 rfl
  have hInt41 : (4 : Int) * 50539895343155093898285882739644852050000000 < (68896591300147076715056165934166955946516041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4530192527820854552024966843921459639548122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68896591300147076715056165934166955946516041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G015082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G015082P04LogDown_exact : rdn (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK) = q11EdgeS002G015082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogArgument = N3.frac (68896591300147076715056165934166955946516041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101079790686310187796571765479289704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68896591300147076715056165934166955946516041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (68896591300147076715056165934166955946516041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK) = N3.frac (68896591300147076715056165934166955946516041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101079790686310187796571765479289704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749433717010 : Int) * 101079790686310187796571765479289704100000000 ≤ (68896591300147076715056165934166955946516041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8289544963431995179382269018698295005154816 rfl
  have hInt18 : (68896591300147076715056165934166955946516041 : Int) * 1099511627776 < ((749433717010 : Int)+1) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92790245722878192617189496460591409094845183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK)) = N3.frac (749433717010) 1099511627776 := root129_rdn_cert (749433717010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P04LogDown = N3.frac (374716858505) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749433717010 : Int) * 549755813888 = (374716858505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK)) = q11EdgeS002G015082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P04LogUp_exact : rup (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK) = q11EdgeS002G015082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogArgument = N3.frac (68896591300147076715056165934166955946516041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101079790686310187796571765479289704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68896591300147076715056165934166955946516041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (68896591300147076715056165934166955946516041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK) = N3.frac (68896591300147076715056165934166955946516041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101079790686310187796571765479289704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749433717011 : Int)-1) * 101079790686310187796571765479289704100000000 < (68896591300147076715056165934166955946516041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8289544963431995179382269018698295005154815 rfl
  have hInt18 : (68896591300147076715056165934166955946516041 : Int) * 1099511627776 ≤ (749433717011 : Int) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92790245722878192617189496460591409094845184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK)) = N3.frac (749433717011) 1099511627776 := root129_rup_cert (749433717011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P04LogUp = N3.frac (749433717011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749433717011 : Int) * 1099511627776 = (749433717011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P04LogArgument / pow2z q11EdgeS002G015082P04LogK)) = q11EdgeS002G015082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P04LogY_exact : logCoordinate q11EdgeS002G015082P04LogDown = q11EdgeS002G015082P04LogY := by
  have hBridge1 : q11EdgeS002G015082P04LogDown = N3.frac (374716858505) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374716858505 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175038955383 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P04LogDown - (1 : Rat)) = N3.frac (-175038955383) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374716858505 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924472672393 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P04LogDown + (1 : Rat)) = N3.frac (924472672393) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175038955383 : Int) * 549755813888 * (924472672393 : Int) = (-175038955383 : Int) * 549755813888 * (924472672393 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P04LogDown - (1 : Rat)) / (q11EdgeS002G015082P04LogDown + (1 : Rat))) = N3.frac (-175038955383) (924472672393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P04LogDown = ((q11EdgeS002G015082P04LogDown - (1 : Rat)) / (q11EdgeS002G015082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P04LogDown = N3.frac (-175038955383) (924472672393) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt23 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175038955383 : Int) * 924472672393 = (-175038955383 : Int) * 924472672393 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P04LogDown = q11EdgeS002G015082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P04LogH0 : Rat := ((177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948 : Rat) / 175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865)
def q11EdgeS002G015082P04LogH1 : Rat := ((209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041 : Rat) / 616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155)
def q11EdgeS002G015082P04LogH2 : Rat := ((49334090614259705557842703245242364689712437443910061332460350134994550368 : Rat) / 240339523942675282539057193619334662918293837895501460933812654876797386865)
def q11EdgeS002G015082P04LogH3 : Rat := ((8265288505613198496269734582375980188102033303191 : Rat) / 56242813343421665964876901983032159217399256039277)
def q11EdgeS002G015082P04LogH4 : Rat := ((9676894665130152929901140 : Rat) / 84610322478144055330298451)
def q11EdgeS002G015082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P04LogP1 : Rat := ((30638635901571864676689 : Rat) / 854649722001455104346449)
def q11EdgeS002G015082P04LogP2 : Rat := ((938726009909088389028761735632022614500002721 : Rat) / 730426147317164493050349376403015054771418909601)
def q11EdgeS002G015082P04LogP3 : Rat := ((28761284428939901508435089676785015686532887635744467160434285270769 : Rat) / 624258503747208526075473230180090033554009968559744054373539363316356849)
def q11EdgeS002G015082P04LogP4 : Rat := ((881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841 : Rat) / 533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201)
def q11EdgeS002G015082P04LogP5 : Rat := ((26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449 : Rat) / 455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249)
def q11EdgeS002G015082P04LogP6 : Rat := ((827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361 : Rat) / 389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801)
theorem q11EdgeS002G015082P04LogH6_exact : hsum (q11EdgeS002G015082P04LogY ^ 2) 6 0 = q11EdgeS002G015082P04LogH6 := by
  have hBridge1 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt2 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge6 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge8 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P04LogH5_exact : hsum (q11EdgeS002G015082P04LogY ^ 2) 5 1 = q11EdgeS002G015082P04LogH5 := by
  have hBridge1 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt2 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge6 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge8 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638635901571864676689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 854649722001455104346449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH6)) = q11EdgeS002G015082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 5 0 q11EdgeS002G015082P04LogH6 q11EdgeS002G015082P04LogH5 q11EdgeS002G015082P04LogH6_exact hBridge32
theorem q11EdgeS002G015082P04LogH4_exact : hsum (q11EdgeS002G015082P04LogY ^ 2) 4 2 = q11EdgeS002G015082P04LogH4 := by
  have hBridge1 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt2 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge6 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge8 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogH4 = N3.frac (9676894665130152929901140) (84610322478144055330298451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9401146942016006147810939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638635901571864676689 : Int) * (1 : Int) * (9401146942016006147810939 : Int) = (30638635901571864676689 : Int) * 854649722001455104346449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH5) = N3.frac (30638635901571864676689) (9401146942016006147810939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9401146942016006147810939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84610322478144055330298451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9401146942016006147810939 + (30638635901571864676689 : Int) * 9) * (84610322478144055330298451 : Int) = (9676894665130152929901140 : Int) * 9 * 9401146942016006147810939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH5)) = N3.frac (9676894665130152929901140) (84610322478144055330298451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84610322478144055330298451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84610322478144055330298451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9676894665130152929901140 : Int) * 84610322478144055330298451 = (9676894665130152929901140 : Int) * 84610322478144055330298451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH5)) = q11EdgeS002G015082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 4 1 q11EdgeS002G015082P04LogH5 q11EdgeS002G015082P04LogH4 q11EdgeS002G015082P04LogH5_exact hBridge32
theorem q11EdgeS002G015082P04LogH3_exact : hsum (q11EdgeS002G015082P04LogY ^ 2) 3 3 = q11EdgeS002G015082P04LogH3 := by
  have hBridge1 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt2 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge6 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge8 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogH3 = N3.frac (8265288505613198496269734582375980188102033303191) (56242813343421665964876901983032159217399256039277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P04LogH4 = N3.frac (9676894665130152929901140) (84610322478144055330298451) := rfl
  have hInt19 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84610322478144055330298451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8034687620488809423553843140433165602485608005611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638635901571864676689 : Int) * (9676894665130152929901140 : Int) * (8034687620488809423553843140433165602485608005611 : Int) = (32942983589198438959413063134687797945203613940 : Int) * 854649722001455104346449 * 84610322478144055330298451 := rfl
  have hBridge23 : ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH4) = N3.frac (32942983589198438959413063134687797945203613940) (8034687620488809423553843140433165602485608005611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8034687620488809423553843140433165602485608005611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56242813343421665964876901983032159217399256039277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8034687620488809423553843140433165602485608005611 + (32942983589198438959413063134687797945203613940 : Int) * 7) * (56242813343421665964876901983032159217399256039277 : Int) = (8265288505613198496269734582375980188102033303191 : Int) * 7 * 8034687620488809423553843140433165602485608005611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH4)) = N3.frac (8265288505613198496269734582375980188102033303191) (56242813343421665964876901983032159217399256039277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56242813343421665964876901983032159217399256039277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56242813343421665964876901983032159217399256039277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8265288505613198496269734582375980188102033303191 : Int) * 56242813343421665964876901983032159217399256039277 = (8265288505613198496269734582375980188102033303191 : Int) * 56242813343421665964876901983032159217399256039277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH4)) = q11EdgeS002G015082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 3 2 q11EdgeS002G015082P04LogH4 q11EdgeS002G015082P04LogH3 q11EdgeS002G015082P04LogH4_exact hBridge32
theorem q11EdgeS002G015082P04LogH2_exact : hsum (q11EdgeS002G015082P04LogY ^ 2) 2 4 = q11EdgeS002G015082P04LogH2 := by
  have hBridge1 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt2 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge6 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge8 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogH2 = N3.frac (49334090614259705557842703245242364689712437443910061332460350134994550368) (240339523942675282539057193619334662918293837895501460933812654876797386865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P04LogH3 = N3.frac (8265288505613198496269734582375980188102033303191) (56242813343421665964876901983032159217399256039277) := rfl
  have hInt19 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56242813343421665964876901983032159217399256039277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48067904788535056507811438723866932583658767579100292186762530975359477373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638635901571864676689 : Int) * (8265288505613198496269734582375980188102033303191 : Int) * (48067904788535056507811438723866932583658767579100292186762530975359477373 : Int) = (253237165144929810006252904275086421210733972961953829139563831927014599 : Int) * 854649722001455104346449 * 56242813343421665964876901983032159217399256039277 := rfl
  have hBridge23 : ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH3) = N3.frac (253237165144929810006252904275086421210733972961953829139563831927014599) (48067904788535056507811438723866932583658767579100292186762530975359477373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48067904788535056507811438723866932583658767579100292186762530975359477373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240339523942675282539057193619334662918293837895501460933812654876797386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48067904788535056507811438723866932583658767579100292186762530975359477373 + (253237165144929810006252904275086421210733972961953829139563831927014599 : Int) * 5) * (240339523942675282539057193619334662918293837895501460933812654876797386865 : Int) = (49334090614259705557842703245242364689712437443910061332460350134994550368 : Int) * 5 * 48067904788535056507811438723866932583658767579100292186762530975359477373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH3)) = N3.frac (49334090614259705557842703245242364689712437443910061332460350134994550368) (240339523942675282539057193619334662918293837895501460933812654876797386865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240339523942675282539057193619334662918293837895501460933812654876797386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240339523942675282539057193619334662918293837895501460933812654876797386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49334090614259705557842703245242364689712437443910061332460350134994550368 : Int) * 240339523942675282539057193619334662918293837895501460933812654876797386865 = (49334090614259705557842703245242364689712437443910061332460350134994550368 : Int) * 240339523942675282539057193619334662918293837895501460933812654876797386865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH3)) = q11EdgeS002G015082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 2 3 q11EdgeS002G015082P04LogH3 q11EdgeS002G015082P04LogH2 q11EdgeS002G015082P04LogH3_exact hBridge32
theorem q11EdgeS002G015082P04LogH1_exact : hsum (q11EdgeS002G015082P04LogY ^ 2) 1 5 = q11EdgeS002G015082P04LogH1 := by
  have hBridge1 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt2 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge6 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge8 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogH1 = N3.frac (209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041) (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P04LogH2 = N3.frac (49334090614259705557842703245242364689712437443910061332460350134994550368) (240339523942675282539057193619334662918293837895501460933812654876797386865) := rfl
  have hInt19 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240339523942675282539057193619334662918293837895501460933812654876797386865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205406107323569493244189154973604164727121631289279324307753923493406051102919009384228386841992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638635901571864676689 : Int) * (49334090614259705557842703245242364689712437443910061332460350134994550368 : Int) * (205406107323569493244189154973604164727121631289279324307753923493406051102919009384228386841992385 : Int) = (1511529239865456981021078135692487976108016507195927711799075345100955826015217957618973245971552 : Int) * 854649722001455104346449 * 240339523942675282539057193619334662918293837895501460933812654876797386865 := rfl
  have hBridge23 : ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH2) = N3.frac (1511529239865456981021078135692487976108016507195927711799075345100955826015217957618973245971552) (205406107323569493244189154973604164727121631289279324307753923493406051102919009384228386841992385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205406107323569493244189154973604164727121631289279324307753923493406051102919009384228386841992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205406107323569493244189154973604164727121631289279324307753923493406051102919009384228386841992385 + (1511529239865456981021078135692487976108016507195927711799075345100955826015217957618973245971552 : Int) * 3) * (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 : Int) = (209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041 : Int) * 3 * 205406107323569493244189154973604164727121631289279324307753923493406051102919009384228386841992385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH2)) = N3.frac (209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041) (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041 : Int) * 616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 = (209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041 : Int) * 616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH2)) = q11EdgeS002G015082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 1 4 q11EdgeS002G015082P04LogH2 q11EdgeS002G015082P04LogH1 q11EdgeS002G015082P04LogH2_exact hBridge32
theorem q11EdgeS002G015082P04LogH0_exact : hsum (q11EdgeS002G015082P04LogY ^ 2) 0 6 = q11EdgeS002G015082P04LogH0 := by
  have hBridge1 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt2 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge6 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge8 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P04LogH0 = N3.frac (177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948) (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P04LogH1 = N3.frac (209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041) (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155) := rfl
  have hInt19 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30638635901571864676689 : Int) * (209940695043165864187252389380681628655445680810867107443151149528708918580964663257085306579907041 : Int) * (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) = (2144098838783497352959988411883142558327438210586902717027954378758480853528741242442934549540659412720363308448379889083 : Int) * 854649722001455104346449 * 616218321970708479732567464920812494181364893867837972923261770480218153308757028152685160525977155 := rfl
  have hBridge23 : ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH1) = N3.frac (2144098838783497352959988411883142558327438210586902717027954378758480853528741242442934549540659412720363308448379889083) (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 + (2144098838783497352959988411883142558327438210586902717027954378758480853528741242442934549540659412720363308448379889083 : Int) * 1) * (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) = (177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948 : Int) * 1 * 175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH1)) = N3.frac (177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948) (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948 : Int) * 175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 = (177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948 : Int) * 175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P04LogY ^ 2) * q11EdgeS002G015082P04LogH1)) = q11EdgeS002G015082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 0 5 q11EdgeS002G015082P04LogH1 q11EdgeS002G015082P04LogH0 q11EdgeS002G015082P04LogH1_exact hBridge32
theorem q11EdgeS002G015082P04LogP0_exact : (q11EdgeS002G015082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P04LogP0 := by
  have hBridge1 : q11EdgeS002G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P04LogP1_exact : (q11EdgeS002G015082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P04LogP1 := by
  have hBridge1 : q11EdgeS002G015082P04LogP1 = N3.frac (30638635901571864676689) (854649722001455104346449) := rfl
  have hBridge2 : q11EdgeS002G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt4 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge8 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge10 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30638635901571864676689 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 1 * 854649722001455104346449 := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogP0 * (q11EdgeS002G015082P04LogY ^ 2)) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30638635901571864676689 : Int) * 854649722001455104346449 = (30638635901571864676689 : Int) * 854649722001455104346449 := rfl
  have hBridge19 : (q11EdgeS002G015082P04LogP0 * (q11EdgeS002G015082P04LogY ^ 2)) = q11EdgeS002G015082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 0 q11EdgeS002G015082P04LogP0 q11EdgeS002G015082P04LogP1 q11EdgeS002G015082P04LogP0_exact hBridge19
theorem q11EdgeS002G015082P04LogP2_exact : (q11EdgeS002G015082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P04LogP2 := by
  have hBridge1 : q11EdgeS002G015082P04LogP2 = N3.frac (938726009909088389028761735632022614500002721) (730426147317164493050349376403015054771418909601) := rfl
  have hBridge2 : q11EdgeS002G015082P04LogP1 = N3.frac (30638635901571864676689) (854649722001455104346449) := rfl
  have hBridge3 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt4 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge8 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge10 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge9.trans hBridge8
  have hInt11 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (730426147317164493050349376403015054771418909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30638635901571864676689 : Int) * (30638635901571864676689 : Int) * (730426147317164493050349376403015054771418909601 : Int) = (938726009909088389028761735632022614500002721 : Int) * 854649722001455104346449 * 854649722001455104346449 := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogP1 * (q11EdgeS002G015082P04LogY ^ 2)) = N3.frac (938726009909088389028761735632022614500002721) (730426147317164493050349376403015054771418909601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (730426147317164493050349376403015054771418909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (730426147317164493050349376403015054771418909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (938726009909088389028761735632022614500002721 : Int) * 730426147317164493050349376403015054771418909601 = (938726009909088389028761735632022614500002721 : Int) * 730426147317164493050349376403015054771418909601 := rfl
  have hBridge19 : (q11EdgeS002G015082P04LogP1 * (q11EdgeS002G015082P04LogY ^ 2)) = q11EdgeS002G015082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 1 q11EdgeS002G015082P04LogP1 q11EdgeS002G015082P04LogP2 q11EdgeS002G015082P04LogP1_exact hBridge19
theorem q11EdgeS002G015082P04LogP3_exact : (q11EdgeS002G015082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P04LogP3 := by
  have hBridge1 : q11EdgeS002G015082P04LogP3 = N3.frac (28761284428939901508435089676785015686532887635744467160434285270769) (624258503747208526075473230180090033554009968559744054373539363316356849) := rfl
  have hBridge2 : q11EdgeS002G015082P04LogP2 = N3.frac (938726009909088389028761735632022614500002721) (730426147317164493050349376403015054771418909601) := rfl
  have hBridge3 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt4 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge8 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge10 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge9.trans hBridge8
  have hInt11 : (730426147317164493050349376403015054771418909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (624258503747208526075473230180090033554009968559744054373539363316356849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (938726009909088389028761735632022614500002721 : Int) * (30638635901571864676689 : Int) * (624258503747208526075473230180090033554009968559744054373539363316356849 : Int) = (28761284428939901508435089676785015686532887635744467160434285270769 : Int) * 730426147317164493050349376403015054771418909601 * 854649722001455104346449 := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogP2 * (q11EdgeS002G015082P04LogY ^ 2)) = N3.frac (28761284428939901508435089676785015686532887635744467160434285270769) (624258503747208526075473230180090033554009968559744054373539363316356849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (624258503747208526075473230180090033554009968559744054373539363316356849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (624258503747208526075473230180090033554009968559744054373539363316356849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28761284428939901508435089676785015686532887635744467160434285270769 : Int) * 624258503747208526075473230180090033554009968559744054373539363316356849 = (28761284428939901508435089676785015686532887635744467160434285270769 : Int) * 624258503747208526075473230180090033554009968559744054373539363316356849 := rfl
  have hBridge19 : (q11EdgeS002G015082P04LogP2 * (q11EdgeS002G015082P04LogY ^ 2)) = q11EdgeS002G015082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 2 q11EdgeS002G015082P04LogP2 q11EdgeS002G015082P04LogP3 q11EdgeS002G015082P04LogP2_exact hBridge19
theorem q11EdgeS002G015082P04LogP4_exact : (q11EdgeS002G015082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P04LogP4 := by
  have hBridge1 : q11EdgeS002G015082P04LogP4 = N3.frac (881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841) (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201) := rfl
  have hBridge2 : q11EdgeS002G015082P04LogP3 = N3.frac (28761284428939901508435089676785015686532887635744467160434285270769) (624258503747208526075473230180090033554009968559744054373539363316356849) := rfl
  have hBridge3 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt4 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge8 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge10 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge9.trans hBridge8
  have hInt11 : (624258503747208526075473230180090033554009968559744054373539363316356849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28761284428939901508435089676785015686532887635744467160434285270769 : Int) * (30638635901571864676689 : Int) * (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 : Int) = (881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841 : Int) * 624258503747208526075473230180090033554009968559744054373539363316356849 * 854649722001455104346449 := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogP3 * (q11EdgeS002G015082P04LogY ^ 2)) = N3.frac (881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841) (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841 : Int) * 533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 = (881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841 : Int) * 533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 := rfl
  have hBridge19 : (q11EdgeS002G015082P04LogP3 * (q11EdgeS002G015082P04LogY ^ 2)) = q11EdgeS002G015082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 3 q11EdgeS002G015082P04LogP3 q11EdgeS002G015082P04LogP4 q11EdgeS002G015082P04LogP3_exact hBridge19
theorem q11EdgeS002G015082P04LogP5_exact : (q11EdgeS002G015082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P04LogP5 := by
  have hBridge1 : q11EdgeS002G015082P04LogP5 = N3.frac (26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449) (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249) := rfl
  have hBridge2 : q11EdgeS002G015082P04LogP4 = N3.frac (881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841) (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201) := rfl
  have hBridge3 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt4 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge8 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge10 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge9.trans hBridge8
  have hInt11 : (533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881206521679837912348859479670432603836612077838258365562977994760780919717068109007403841 : Int) * (30638635901571864676689 : Int) * (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 : Int) = (26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449 : Int) * 533522356684596086348543259671699129161354886465660582617542658424431301566023400997995809979201 * 854649722001455104346449 := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogP4 * (q11EdgeS002G015082P04LogY ^ 2)) = N3.frac (26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449) (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449 : Int) * 455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 = (26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449 : Int) * 455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 := rfl
  have hBridge19 : (q11EdgeS002G015082P04LogP4 * (q11EdgeS002G015082P04LogY ^ 2)) = q11EdgeS002G015082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 4 q11EdgeS002G015082P04LogP4 q11EdgeS002G015082P04LogP5 q11EdgeS002G015082P04LogP4_exact hBridge19
theorem q11EdgeS002G015082P04LogP6_exact : (q11EdgeS002G015082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P04LogP6 := by
  have hBridge1 : q11EdgeS002G015082P04LogP6 = N3.frac (827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361) (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801) := rfl
  have hBridge2 : q11EdgeS002G015082P04LogP5 = N3.frac (26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449) (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249) := rfl
  have hBridge3 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hInt4 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge8 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge10 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge9.trans hBridge8
  have hInt11 : (455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26998965771839147571769336067150001271028957855531257817325527789008174176081057243647586017180407347240721762449 : Int) * (30638635901571864676689 : Int) * (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 : Int) = (827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361 : Int) * 455974733822051217580209961438043212216081838720858075219978832983131929871209124461551368467021989379560625663388207249 * 854649722001455104346449 := rfl
  have hBridge15 : (q11EdgeS002G015082P04LogP5 * (q11EdgeS002G015082P04LogY ^ 2)) = N3.frac (827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361) (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361 : Int) * 389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 = (827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361 : Int) * 389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 := rfl
  have hBridge19 : (q11EdgeS002G015082P04LogP5 * (q11EdgeS002G015082P04LogY ^ 2)) = q11EdgeS002G015082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04LogY ^ 2) 5 q11EdgeS002G015082P04LogP5 q11EdgeS002G015082P04LogP6 q11EdgeS002G015082P04LogP5_exact hBridge19
def q11EdgeS002G015082P04LogPositive : QI := ⟨((1102800104605 : Rat) / 1099511627776), ((137850013305 : Rat) / 137438953472)⟩
theorem q11EdgeS002G015082P04LogPositive_exact : logPos q11EdgeS002G015082P04LogArgument q11EdgeS002G015082P04LogK = q11EdgeS002G015082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P04LogArgument q11EdgeS002G015082P04LogK q11EdgeS002G015082P04LogDown q11EdgeS002G015082P04LogUp q11EdgeS002G015082P04LogY q11EdgeS002G015082P04LogH0 q11EdgeS002G015082P04LogP6 q11EdgeS002G015082P04LogPositive
    q11EdgeS002G015082P04LogDown_exact q11EdgeS002G015082P04LogUp_exact q11EdgeS002G015082P04LogY_exact q11EdgeS002G015082P04LogH0_exact q11EdgeS002G015082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P04LogDown = N3.frac (374716858505) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082P04LogUp = N3.frac (749433717011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P04LogY = N3.frac (-175038955383) (924472672393) := rfl
  have hBridge7 : q11EdgeS002G015082P04LogH0 = N3.frac (177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948) (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865) := rfl
  have hBridge8 : q11EdgeS002G015082P04LogP6 = N3.frac (827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361) (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374716858505 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374716858504 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924472672393 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924472672392 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175038955383 : Int) * 1 < (0 : Int) * 924472672393 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175038955382 rfl
  have hBridge16 : q11EdgeS002G015082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082P04LogY) = N3.frac (175038955383) (924472672393) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175038955383) (924472672393))
  have hInt18 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175038955383 : Int) * (177694371360273216121340823565529779261518946118117261676719805077264273853944254160140211409344125323851204188852839679948 : Int) * (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 : Int) = (-31103437140341096495353292730223242008914853498378308414593493730711718098820441762505994601904373901854751355743434910691269971760084 : Int) * 924472672393 * 175550272521489718768380835153646636703191507907530358959691850698505793000415512917697276859803465911130840880404459790865 := rfl
  have hBridge22 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0) = N3.frac (-31103437140341096495353292730223242008914853498378308414593493730711718098820441762505994601904373901854751355743434910691269971760084) (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31103437140341096495353292730223242008914853498378308414593493730711718098820441762505994601904373901854751355743434910691269971760084 : Int) * (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 : Int) = (-62206874280682192990706585460446484017829706996756616829186987461423436197640883525011989203808747803709502711486869821382539943520168 : Int) * 1 * 162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) = N3.frac (-62206874280682192990706585460446484017829706996756616829186987461423436197640883525011989203808747803709502711486869821382539943520168) (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360265779666038628323517512046475221182264092502437495155099913578484700070426652786312495642123145843726294185853107140843314996279629634181957420705330793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175038955383 : Int) * (827211482002380836421699125584959406488468381633618881236006805042117365265465620484439825895665059619743941927137060588486903645851361 : Int) * (360265779666038628323517512046475221182264092502437495155099913578484700070426652786312495642123145843726294185853107140843314996279629634181957420705330793 : Int) = (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263 : Int) * 924472672393 * 389698679500703561391743348817476007659635850752547291965109410866605585935427907936784666602850940594170288824226254286640932812376029909208801 := rfl
  have hBridge32 : ((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) = N3.frac (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263) (360265779666038628323517512046475221182264092502437495155099913578484700070426652786312495642123145843726294185853107140843314996279629634181957420705330793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (924472672393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175038955383 : Int) * (-175038955383 : Int) * (854649722001455104346449 : Int) = (30638635901571864676689 : Int) * 924472672393 * 924472672393 := rfl
  have hBridge37 : (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) = N3.frac (30638635901571864676689) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082P04LogY ^ 2) = (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogY) := pow_two q11EdgeS002G015082P04LogY
  have hBridge39 : (q11EdgeS002G015082P04LogY ^ 2) = N3.frac (30638635901571864676689) (854649722001455104346449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 854649722001455104346449 - (30638635901571864676689 : Int) * 1) * (854649722001455104346449 : Int) = (824011086099883239669760 : Int) * 1 * 854649722001455104346449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2)) = N3.frac (824011086099883239669760) (854649722001455104346449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (360265779666038628323517512046475221182264092502437495155099913578484700070426652786312495642123145843726294185853107140843314996279629634181957420705330793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (854649722001455104346449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (347350486105614493437973009595112962835111052479837648373185662289138798830796342062057332049515313444801323087509478991647940984200853380517037552770744320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (824011086099883239669760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263 : Int) * 854649722001455104346449 * (347350486105614493437973009595112962835111052479837648373185662289138798830796342062057332049515313444801323087509478991647940984200853380517037552770744320 : Int) = (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263 : Int) * 360265779666038628323517512046475221182264092502437495155099913578484700070426652786312495642123145843726294185853107140843314996279629634181957420705330793 * (824011086099883239669760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))) = N3.frac (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263) (347350486105614493437973009595112962835111052479837648373185662289138798830796342062057332049515313444801323087509478991647940984200853380517037552770744320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (347350486105614493437973009595112962835111052479837648373185662289138798830796342062057332049515313444801323087509478991647940984200853380517037552770744320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263 : Int) * (173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 : Int) = (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263 : Int) * 1 * 347350486105614493437973009595112962835111052479837648373185662289138798830796342062057332049515313444801323087509478991647940984200853380517037552770744320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2)))) = N3.frac (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263) (173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G015082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G015082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G015082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((749433717011 : Int) * 549755813888 - (374716858505 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G015082P04LogUp - q11EdgeS002G015082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749433717010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374716858505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (749433717010 : Int) = (1 : Int) * 1099511627776 * (374716858505 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082P04LogUp - q11EdgeS002G015082P04LogDown) / q11EdgeS002G015082P04LogDown) = N3.frac (1) (749433717010) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (110520609215422793366627775780263215447535334879948342664195438001089617809798836110654605652118508823345875527843925133706163040427544257437239221336145920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62206874280682192990706585460446484017829706996756616829186987461423436197640883525011989203808747803709502711486869821382539943520168 : Int) * 173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 - (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263 : Int) * 162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945) * (110520609215422793366627775780263215447535334879948342664195438001089617809798836110654605652118508823345875527843925133706163040427544257437239221336145920 : Int) = (-42362937314376352679105922359955987460208287666136634053601878199269810082926540554663102194048549899086740735306588879968602759285819380852650108103649539 : Int) * 162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 * 173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) = N3.frac (-42362937314376352679105922359955987460208287666136634053601878199269810082926540554663102194048549899086740735306588879968602759285819380852650108103649539) (110520609215422793366627775780263215447535334879948342664195438001089617809798836110654605652118508823345875527843925133706163040427544257437239221336145920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (110520609215422793366627775780263215447535334879948342664195438001089617809798836110654605652118508823345875527843925133706163040427544257437239221336145920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10540066644232062660849359109903642220262082565302690760058921623333894520740398036065540852748728639921748688492195618982902816813234735244487688192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42362937314376352679105922359955987460208287666136634053601878199269810082926540554663102194048549899086740735306588879968602759285819380852650108103649539 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 110520609215422793366627775780263215447535334879948342664195438001089617809798836110654605652118508823345875527843925133706163040427544257437239221336145920) * (10540066644232062660849359109903642220262082565302690760058921623333894520740398036065540852748728639921748688492195618982902816813234735244487688192000000000000000000000 : Int) = (10571590426301887915484055586230201482054404499968914500418320274689570833121592591801631909420146270648108845471150324292103450455961068262775819473815350773968119686253 : Int) * 110520609215422793366627775780263215447535334879948342664195438001089617809798836110654605652118508823345875527843925133706163040427544257437239221336145920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) + ((q11EdgeS002G015082P04LogK : Rat) * L2.lo)) = N3.frac (10571590426301887915484055586230201482054404499968914500418320274689570833121592591801631909420146270648108845471150324292103450455961068262775819473815350773968119686253) (10540066644232062660849359109903642220262082565302690760058921623333894520740398036065540852748728639921748688492195618982902816813234735244487688192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1215726701369650727032905533582895369922888683679431769306149818011985795907787197217200662173303597056804630806283176470767793444702986831809631434697605120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62206874280682192990706585460446484017829706996756616829186987461423436197640883525011989203808747803709502711486869821382539943520168 : Int) * 173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 + (144794233690520046726192014616315823328201177756773232005495771040851560934551350694696273530699604383892394796868686985273926850745996411128826263 : Int) * 162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945) * (1215726701369650727032905533582895369922888683679431769306149818011985795907787197217200662173303597056804630806283176470767793444702986831809631434697605120 : Int) = (-465992308431020607802884491792827657433869637732686485994795412115027116340270093017575214408786219460159686713878950523493012558309037278935201433336577247 : Int) * 162291429577261034831279039264056904992195852467337982476244896583031614187085802986437414202361309331626805113388763849576480439089945 * 173675243052807246718986504797556481417555526239918824186592831144569399415398171031028666024757656722400661543754739495823970492100426690258518776385372160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) = N3.frac (-465992308431020607802884491792827657433869637732686485994795412115027116340270093017575214408786219460159686713878950523493012558309037278935201433336577247) (1215726701369650727032905533582895369922888683679431769306149818011985795907787197217200662173303597056804630806283176470767793444702986831809631434697605120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1215726701369650727032905533582895369922888683679431769306149818011985795907787197217200662173303597056804630806283176470767793444702986831809631434697605120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749433717010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (243145340273930145406581106716579073984577736735886353861229963602397159181557439443440132434660719411360926161256635294153558688940597366361926286939521024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-465992308431020607802884491792827657433869637732686485994795412115027116340270093017575214408786219460159686713878950523493012558309037278935201433336577247 : Int) * 749433717010 + (1 : Int) * 1215726701369650727032905533582895369922888683679431769306149818011985795907787197217200662173303597056804630806283176470767793444702986831809631434697605120) * (243145340273930145406581106716579073984577736735886353861229963602397159181557439443440132434660719411360926161256635294153558688940597366361926286939521024 : Int) = (-93198461685879682808015828627723717214080668228905548394735521093939954559883069748141021924958338722321416208437427109992463602585886910303787907309089427 : Int) * 1215726701369650727032905533582895369922888683679431769306149818011985795907787197217200662173303597056804630806283176470767793444702986831809631434697605120 * 749433717010 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) + ((q11EdgeS002G015082P04LogUp - q11EdgeS002G015082P04LogDown) / q11EdgeS002G015082P04LogDown)) = N3.frac (-93198461685879682808015828627723717214080668228905548394735521093939954559883069748141021924958338722321416208437427109992463602585886910303787907309089427) (243145340273930145406581106716579073984577736735886353861229963602397159181557439443440132434660719411360926161256635294153558688940597366361926286939521024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (243145340273930145406581106716579073984577736735886353861229963602397159181557439443440132434660719411360926161256635294153558688940597366361926286939521024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (115940733086552689269342950208940064422882908218329598360648137856672839728144378396720949380236015039139235573414151808811930984945582087689364570112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-93198461685879682808015828627723717214080668228905548394735521093939954559883069748141021924958338722321416208437427109992463602585886910303787907309089427 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 243145340273930145406581106716579073984577736735886353861229963602397159181557439443440132434660719411360926161256635294153558688940597366361926286939521024) * (115940733086552689269342950208940064422882908218329598360648137856672839728144378396720949380236015039139235573414151808811930984945582087689364570112000000000000000000000 : Int) = (116287494882796630091461606403941893564518771369521667231250696003765588617480533131229559327821088049011585259713669852518725876237032569257705038485278925467653533970257 : Int) * 243145340273930145406581106716579073984577736735886353861229963602397159181557439443440132434660719411360926161256635294153558688940597366361926286939521024 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) + ((q11EdgeS002G015082P04LogUp - q11EdgeS002G015082P04LogDown) / q11EdgeS002G015082P04LogDown)) + ((q11EdgeS002G015082P04LogK : Rat) * L2.hi)) = N3.frac (116287494882796630091461606403941893564518771369521667231250696003765588617480533131229559327821088049011585259713669852518725876237032569257705038485278925467653533970257) (115940733086552689269342950208940064422882908218329598360648137856672839728144378396720949380236015039139235573414151808811930984945582087689364570112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10540066644232062660849359109903642220262082565302690760058921623333894520740398036065540852748728639921748688492195618982902816813234735244487688192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1102800104605 : Int) * 10540066644232062660849359109903642220262082565302690760058921623333894520740398036065540852748728639921748688492195618982902816813234735244487688192000000000000000000000 ≤ (10571590426301887915484055586230201482054404499968914500418320274689570833121592591801631909420146270648108845471150324292103450455961068262775819473815350773968119686253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1576523656189608041088431010566840820206410073771435979518193501827429722899998172529168441854174496293650369132989625635504792047990990054812814582108722962026440163328 rfl
  have hInt115 : (10571590426301887915484055586230201482054404499968914500418320274689570833121592591801631909420146270648108845471150324292103450455961068262775819473815350773968119686253 : Int) * 1099511627776 < ((1102800104605 : Int)+1) * 10540066644232062660849359109903642220262082565302690760058921623333894520740398036065540852748728639921748688492195618982902816813234735244487688192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8963542988042454619760928099336801400055672491531254780540728121506464797840399863536372410894554143628098319359205993347398024765243745189674873609891277037973559836671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) + ((q11EdgeS002G015082P04LogK : Rat) * L2.lo))) = N3.frac (1102800104605) 1099511627776 := root129_rdn_cert (1102800104605 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (115940733086552689269342950208940064422882908218329598360648137856672839728144378396720949380236015039139235573414151808811930984945582087689364570112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1102800106440 : Int)-1) * 115940733086552689269342950208940064422882908218329598360648137856672839728144378396720949380236015039139235573414151808811930984945582087689364570112000000000000000000000 < (116287494882796630091461606403941893564518771369521667231250696003765588617480533131229559327821088049011585259713669852518725876237032569257705038485278925467653533970257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110998365217195986192596841116984896202604209026965442067287587742790071247155851754320455964194435487763041834820273371801564909823643407236678603159919170836186039058431 rfl
  have hInt119 : (116287494882796630091461606403941893564518771369521667231250696003765588617480533131229559327821088049011585259713669852518725876237032569257705038485278925467653533970257 : Int) * 1099511627776 ≤ (1102800106440 : Int) * 115940733086552689269342950208940064422882908218329598360648137856672839728144378396720949380236015039139235573414151808811930984945582087689364570112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4942367869356703076746109091955168220278699191364156293360550113882768480988526642400493416041579551376193738593878437010366075121938680452685966952080829163813960941568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) + ((q11EdgeS002G015082P04LogUp - q11EdgeS002G015082P04LogDown) / q11EdgeS002G015082P04LogDown)) + ((q11EdgeS002G015082P04LogK : Rat) * L2.hi))) = N3.frac (1102800106440) 1099511627776 := root129_rup_cert (1102800106440 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082P04LogPositive.lo = N3.frac (1102800104605) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G015082P04LogPositive.hi = N3.frac (137850013305) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1102800104605 : Int) * 1099511627776 = (1102800104605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) + ((q11EdgeS002G015082P04LogK : Rat) * L2.lo))) = q11EdgeS002G015082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1102800106440 : Int) * 137438953472 = (137850013305 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082P04LogY * q11EdgeS002G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P04LogY) * q11EdgeS002G015082P04LogP6) / ((1 : Rat) - (q11EdgeS002G015082P04LogY ^ 2))))) + ((q11EdgeS002G015082P04LogUp - q11EdgeS002G015082P04LogDown) / q11EdgeS002G015082P04LogDown)) + ((q11EdgeS002G015082P04LogK : Rat) * L2.hi))) = q11EdgeS002G015082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082P04LogValue : QI := ⟨((1102800104605 : Rat) / 1099511627776), ((137850013305 : Rat) / 137438953472)⟩
theorem q11EdgeS002G015082P04LogValue_exact : logI q11EdgeS002G015082P04LogArgument = q11EdgeS002G015082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P04LogArgument q11EdgeS002G015082P04LogK q11EdgeS002G015082P04LogPositive q11EdgeS002G015082P04LogValue q11EdgeS002G015082P04LogK_exact q11EdgeS002G015082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P04LogArgument = N3.frac (68896591300147076715056165934166955946516041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (68896591300147076715056165934166955946516041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68896591300147076715056165934166955946516040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P04LogPositive.lo = N3.frac (1102800104605) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082P04LogPositive.hi = N3.frac (137850013305) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G015082P04LogValue.lo = N3.frac (1102800104605) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082P04LogValue.hi = N3.frac (137850013305) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1102800104605 : Int) * 1099511627776 = (1102800104605 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082P04LogPositive.lo = q11EdgeS002G015082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137850013305 : Int) * 137438953472 = (137850013305 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G015082P04LogPositive.hi = q11EdgeS002G015082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P04AtanMagnitude : Rat := ((8257764557955300398179 : Rat) / 840187958450000000000)
def q11EdgeS002G015082P04AtanReduced : Rat := ((840187958450000000000 : Rat) / 8257764557955300398179)
def q11EdgeS002G015082P04AtanRatio : Rat := ((840187958450000000000 : Rat) / 8257764557955300398179)
def q11EdgeS002G015082P04AtanDown : Rat := ((111870037387 : Rat) / 1099511627776)
def q11EdgeS002G015082P04AtanUp : Rat := ((27967509347 : Rat) / 274877906944)
def q11EdgeS002G015082P04AtanIndex : Nat := 0
theorem q11EdgeS002G015082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P04AtanArgument = q11EdgeS002G015082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P04AtanArgument = N3.frac (8257764557955300398179) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (8257764557955300398179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8257764557955300398179 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P04AtanMagnitude = N3.frac (8257764557955300398179) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8257764557955300398179 : Int) * 840187958450000000000 = (8257764557955300398179 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082P04AtanArgument = q11EdgeS002G015082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P04AtanMagnitude = q11EdgeS002G015082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P04AtanMagnitude = N3.frac (8257764557955300398179) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (8257764557955300398179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7417576599505300398178 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (8257764557955300398179 : Int) = (840187958450000000000 : Int) * 1 * (8257764557955300398179 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P04AtanMagnitude) = N3.frac (840187958450000000000) (8257764557955300398179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P04AtanReduced = N3.frac (840187958450000000000) (8257764557955300398179) := rfl
  have hInt14 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 8257764557955300398179 = (840187958450000000000 : Int) * 8257764557955300398179 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P04AtanMagnitude) = q11EdgeS002G015082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P04AtanIndex_exact : atIdx q11EdgeS002G015082P04AtanReduced = q11EdgeS002G015082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P04AtanReduced = N3.frac (840187958450000000000) (8257764557955300398179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8257764557955300398179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8257764557955300398178 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 8257764557955300398179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536260890355300398178 rfl
  have hBridge13 : q11EdgeS002G015082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082P04AtanIndex]
theorem q11EdgeS002G015082P04AtanRatio_exact : (q11EdgeS002G015082P04AtanReduced - (q11EdgeS002G015082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P04AtanReduced * ((q11EdgeS002G015082P04AtanIndex : Rat) / 4)) = q11EdgeS002G015082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P04AtanReduced = N3.frac (840187958450000000000) (8257764557955300398179) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 8257764557955300398179) * (8257764557955300398179 : Int) = (840187958450000000000 : Int) * 8257764557955300398179 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082P04AtanReduced - ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (8257764557955300398179) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8257764557955300398179 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082P04AtanReduced * ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P04AtanReduced * ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (8257764557955300398179 : Int) = (840187958450000000000 : Int) * 8257764557955300398179 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P04AtanReduced - ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P04AtanReduced * ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (8257764557955300398179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P04AtanRatio = N3.frac (840187958450000000000) (8257764557955300398179) := rfl
  have hInt35 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8257764557955300398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 8257764557955300398179 = (840187958450000000000 : Int) * 8257764557955300398179 := rfl
  have hBridge38 : ((q11EdgeS002G015082P04AtanReduced - ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P04AtanReduced * ((q11EdgeS002G015082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P04AtanDown_exact : rdn q11EdgeS002G015082P04AtanRatio = q11EdgeS002G015082P04AtanDown := by
  have hBridge1 : q11EdgeS002G015082P04AtanRatio = N3.frac (840187958450000000000) (8257764557955300398179) := rfl
  have hInt2 : 0 < (8257764557955300398179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111870037387 : Int) * 8257764557955300398179 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1650770088099283281727 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((111870037387 : Int)+1) * 8257764557955300398179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6606994469856017116451 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P04AtanRatio) = N3.frac (111870037387) 1099511627776 := root129_rdn_cert (111870037387 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111870037387 : Int) * 1099511627776 = (111870037387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P04AtanRatio) = q11EdgeS002G015082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P04AtanUp_exact : rup q11EdgeS002G015082P04AtanRatio = q11EdgeS002G015082P04AtanUp := by
  have hBridge1 : q11EdgeS002G015082P04AtanRatio = N3.frac (840187958450000000000) (8257764557955300398179) := rfl
  have hInt2 : 0 < (8257764557955300398179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111870037388 : Int)-1) * 8257764557955300398179 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1650770088099283281726 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (111870037388 : Int) * 8257764557955300398179 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6606994469856017116452 rfl
  have hBridge5 : (rup q11EdgeS002G015082P04AtanRatio) = N3.frac (111870037388) 1099511627776 := root129_rup_cert (111870037388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P04AtanUp = N3.frac (27967509347) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111870037388 : Int) * 274877906944 = (27967509347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P04AtanRatio) = q11EdgeS002G015082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P04AtanH0 : Rat := ((8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G015082P04AtanH1 : Rat := ((2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G015082P04AtanH2 : Rat := ((1215443471941924470332707831630771604059942384699896082111610204142313680013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G015082P04AtanH3 : Rat := ((143533550743474640971407229417246514508105159364879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G015082P04AtanH4 : Rat := ((13185549868376201921678015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P04AtanP1 : Rat := ((12514905264968777787769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082P04AtanP2 : Rat := ((156622853791143234168531596234106597605997361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082P04AtanP3 : Rat := ((1960120177525213559683592014023745206631282292203873898876432077609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082P04AtanP4 : Rat := ((24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082P04AtanP5 : Rat := ((306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082P04AtanP6 : Rat := ((3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082P04AtanH6_exact : hsum (-q11EdgeS002G015082P04AtanDown ^ 2) 6 0 = q11EdgeS002G015082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge8 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (-12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P04AtanH5_exact : hsum (-q11EdgeS002G015082P04AtanDown ^ 2) 5 1 = q11EdgeS002G015082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge8 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (-12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12514905264968777787769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH6)) = q11EdgeS002G015082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P04AtanDown ^ 2) 5 0 q11EdgeS002G015082P04AtanH6 q11EdgeS002G015082P04AtanH5 q11EdgeS002G015082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60ddf12327371c0e : q11EdgeS002G015082P04AtanH4 = N3.frac (13185549868376201921678015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanH4_exact : hsum (-q11EdgeS002G015082P04AtanDown ^ 2) 4 2 = q11EdgeS002G015082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge8 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (-12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P04AtanH4 = N3.frac (13185549868376201921678015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60ddf12327371c0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12514905264968777787769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12514905264968777787769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH5) = N3.frac (-12514905264968777787769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12514905264968777787769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13185549868376201921678015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH5)) = N3.frac (13185549868376201921678015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13185549868376201921678015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13185549868376201921678015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH5)) = q11EdgeS002G015082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P04AtanDown ^ 2) 4 1 q11EdgeS002G015082P04AtanH5 q11EdgeS002G015082P04AtanH4 q11EdgeS002G015082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e5bc1d7df8972cc : q11EdgeS002G015082P04AtanH3 = N3.frac (143533550743474640971407229417246514508105159364879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanH3_exact : hsum (-q11EdgeS002G015082P04AtanDown ^ 2) 3 3 = q11EdgeS002G015082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge8 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (-12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P04AtanH3 = N3.frac (143533550743474640971407229417246514508105159364879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e5bc1d7df8972cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P04AtanH4 = N3.frac (13185549868376201921678015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60ddf12327371c0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12514905264968777787769 : Int) * (13185549868376201921678015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-165015907469249704393938431666500633976023198535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH4) = N3.frac (-165015907469249704393938431666500633976023198535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-165015907469249704393938431666500633976023198535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143533550743474640971407229417246514508105159364879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH4)) = N3.frac (143533550743474640971407229417246514508105159364879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143533550743474640971407229417246514508105159364879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143533550743474640971407229417246514508105159364879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH4)) = q11EdgeS002G015082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P04AtanDown ^ 2) 3 2 q11EdgeS002G015082P04AtanH4 q11EdgeS002G015082P04AtanH3 q11EdgeS002G015082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_563da626d72f9b29 : q11EdgeS002G015082P04AtanH2 = N3.frac (1215443471941924470332707831630771604059942384699896082111610204142313680013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanH2_exact : hsum (-q11EdgeS002G015082P04AtanDown ^ 2) 2 4 = q11EdgeS002G015082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge8 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (-12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P04AtanH2 = N3.frac (1215443471941924470332707831630771604059942384699896082111610204142313680013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_563da626d72f9b29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P04AtanH3 = N3.frac (143533550743474640971407229417246514508105159364879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e5bc1d7df8972cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12514905264968777787769 : Int) * (143533550743474640971407229417246514508105159364879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1796308789899174013703467276814185481700791166981571173332578670694364951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH3) = N3.frac (-1796308789899174013703467276814185481700791166981571173332578670694364951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1796308789899174013703467276814185481700791166981571173332578670694364951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215443471941924470332707831630771604059942384699896082111610204142313680013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH3)) = N3.frac (1215443471941924470332707831630771604059942384699896082111610204142313680013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215443471941924470332707831630771604059942384699896082111610204142313680013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215443471941924470332707831630771604059942384699896082111610204142313680013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH3)) = q11EdgeS002G015082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P04AtanDown ^ 2) 2 3 q11EdgeS002G015082P04AtanH3 q11EdgeS002G015082P04AtanH2 q11EdgeS002G015082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af45b47fe1e604b3 : q11EdgeS002G015082P04AtanH1 = N3.frac (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanH1_exact : hsum (-q11EdgeS002G015082P04AtanDown ^ 2) 1 5 = q11EdgeS002G015082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge8 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (-12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P04AtanH1 = N3.frac (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af45b47fe1e604b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P04AtanH2 = N3.frac (1215443471941924470332707831630771604059942384699896082111610204142313680013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_563da626d72f9b29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12514905264968777787769 : Int) * (1215443471941924470332707831630771604059942384699896082111610204142313680013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15211159906277921493963387284263377016562176560025137100590730458729032186853342415400259491160997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH2) = N3.frac (-15211159906277921493963387284263377016562176560025137100590730458729032186853342415400259491160997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15211159906277921493963387284263377016562176560025137100590730458729032186853342415400259491160997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH2)) = N3.frac (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH2)) = q11EdgeS002G015082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P04AtanDown ^ 2) 1 4 q11EdgeS002G015082P04AtanH2 q11EdgeS002G015082P04AtanH1 q11EdgeS002G015082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a5d3b7248476b16d : q11EdgeS002G015082P04AtanH0 = N3.frac (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanH0_exact : hsum (-q11EdgeS002G015082P04AtanDown ^ 2) 0 6 = q11EdgeS002G015082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge8 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (-12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P04AtanH0 = N3.frac (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5d3b7248476b16d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P04AtanH1 = N3.frac (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af45b47fe1e604b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12514905264968777787769 : Int) * (2451853866582373223672286683341569315349561546761908812188242326575934751089786492861120950920584283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30684718863825797911349490432507645850010307547583714918538733116200204817266822420897794030061239755454746977689651034627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH1) = N3.frac (-30684718863825797911349490432507645850010307547583714918538733116200204817266822420897794030061239755454746977689651034627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30684718863825797911349490432507645850010307547583714918538733116200204817266822420897794030061239755454746977689651034627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH1)) = N3.frac (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P04AtanDown ^ 2)) * q11EdgeS002G015082P04AtanH1)) = q11EdgeS002G015082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P04AtanDown ^ 2) 0 5 q11EdgeS002G015082P04AtanH1 q11EdgeS002G015082P04AtanH0 q11EdgeS002G015082P04AtanH1_exact hBridge33
theorem q11EdgeS002G015082P04AtanP0_exact : (q11EdgeS002G015082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f07b3e74453db5c : q11EdgeS002G015082P04AtanP1 = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanP1_exact : (q11EdgeS002G015082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P04AtanP1 = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f07b3e74453db5c
  have hBridge2 : q11EdgeS002G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge10 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12514905264968777787769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04AtanP0 * (q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12514905264968777787769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12514905264968777787769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P04AtanP0 * (q11EdgeS002G015082P04AtanDown ^ 2)) = q11EdgeS002G015082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04AtanDown ^ 2) 0 q11EdgeS002G015082P04AtanP0 q11EdgeS002G015082P04AtanP1 q11EdgeS002G015082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fc543b6bb124fa11 : q11EdgeS002G015082P04AtanP2 = N3.frac (156622853791143234168531596234106597605997361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanP2_exact : (q11EdgeS002G015082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P04AtanP2 = N3.frac (156622853791143234168531596234106597605997361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc543b6bb124fa11
  have hBridge2 : q11EdgeS002G015082P04AtanP1 = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f07b3e74453db5c
  have hBridge3 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge10 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12514905264968777787769 : Int) * (12514905264968777787769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (156622853791143234168531596234106597605997361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04AtanP1 * (q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (156622853791143234168531596234106597605997361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156622853791143234168531596234106597605997361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (156622853791143234168531596234106597605997361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P04AtanP1 * (q11EdgeS002G015082P04AtanDown ^ 2)) = q11EdgeS002G015082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04AtanDown ^ 2) 1 q11EdgeS002G015082P04AtanP1 q11EdgeS002G015082P04AtanP2 q11EdgeS002G015082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7f7b5dc9aa4033b : q11EdgeS002G015082P04AtanP3 = N3.frac (1960120177525213559683592014023745206631282292203873898876432077609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanP3_exact : (q11EdgeS002G015082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P04AtanP3 = N3.frac (1960120177525213559683592014023745206631282292203873898876432077609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7f7b5dc9aa4033b
  have hBridge2 : q11EdgeS002G015082P04AtanP2 = N3.frac (156622853791143234168531596234106597605997361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc543b6bb124fa11
  have hBridge3 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge10 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156622853791143234168531596234106597605997361 : Int) * (12514905264968777787769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1960120177525213559683592014023745206631282292203873898876432077609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04AtanP2 * (q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (1960120177525213559683592014023745206631282292203873898876432077609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1960120177525213559683592014023745206631282292203873898876432077609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1960120177525213559683592014023745206631282292203873898876432077609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P04AtanP2 * (q11EdgeS002G015082P04AtanDown ^ 2)) = q11EdgeS002G015082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04AtanDown ^ 2) 2 q11EdgeS002G015082P04AtanP2 q11EdgeS002G015082P04AtanP3 q11EdgeS002G015082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe6e1f8ce58ceae7 : q11EdgeS002G015082P04AtanP4 = N3.frac (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanP4_exact : (q11EdgeS002G015082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P04AtanP4 = N3.frac (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe6e1f8ce58ceae7
  have hBridge2 : q11EdgeS002G015082P04AtanP3 = N3.frac (1960120177525213559683592014023745206631282292203873898876432077609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7f7b5dc9aa4033b
  have hBridge3 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge10 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1960120177525213559683592014023745206631282292203873898876432077609 : Int) * (12514905264968777787769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04AtanP3 * (q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P04AtanP3 * (q11EdgeS002G015082P04AtanDown ^ 2)) = q11EdgeS002G015082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04AtanDown ^ 2) 3 q11EdgeS002G015082P04AtanP3 q11EdgeS002G015082P04AtanP4 q11EdgeS002G015082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2759699be8ec6fe1 : q11EdgeS002G015082P04AtanP5 = N3.frac (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanP5_exact : (q11EdgeS002G015082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P04AtanP5 = N3.frac (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2759699be8ec6fe1
  have hBridge2 : q11EdgeS002G015082P04AtanP4 = N3.frac (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe6e1f8ce58ceae7
  have hBridge3 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge10 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24530718329681830560152619816303682626418081571288619066153875884892681316613835538964321 : Int) * (12514905264968777787769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04AtanP4 * (q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P04AtanP4 * (q11EdgeS002G015082P04AtanDown ^ 2)) = q11EdgeS002G015082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04AtanDown ^ 2) 4 q11EdgeS002G015082P04AtanP4 q11EdgeS002G015082P04AtanP5 q11EdgeS002G015082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3aa75bfff7c78624 : q11EdgeS002G015082P04AtanP6 = N3.frac (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanP6_exact : (q11EdgeS002G015082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P04AtanP6 = N3.frac (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aa75bfff7c78624
  have hBridge2 : q11EdgeS002G015082P04AtanP5 = N3.frac (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2759699be8ec6fe1
  have hBridge3 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111870037387 : Int) * (111870037387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12514905264968777787769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P04AtanDown ^ 2) = (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanDown) := pow_two q11EdgeS002G015082P04AtanDown
  have hBridge10 : (q11EdgeS002G015082P04AtanDown ^ 2) = N3.frac (12514905264968777787769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306999615977601243758223713002148623832593387334810518755433881391361582027476270135702727850581590699801189849 : Int) * (12514905264968777787769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P04AtanP5 * (q11EdgeS002G015082P04AtanDown ^ 2)) = N3.frac (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P04AtanP5 * (q11EdgeS002G015082P04AtanDown ^ 2)) = q11EdgeS002G015082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P04AtanDown ^ 2) 5 q11EdgeS002G015082P04AtanP5 q11EdgeS002G015082P04AtanP6 q11EdgeS002G015082P04AtanP5_exact hBridge19
def q11EdgeS002G015082P04AtanSeries : QI := ⟨((15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Rat) / (45045 * 2 ^ 520)), ((15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082P04AtanShifted : QI := ⟨((15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Rat) / (45045 * 2 ^ 520)), ((15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082P04AtanPositive : QI := ⟨((4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G015082P04AtanValue : QI := ⟨((1615622438105 : Rat) / 1099511627776), ((1615622438107 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_de4f6730470b09f8 : q11EdgeS002G015082P04AtanSeries.lo = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8452da3028dabc8e : q11EdgeS002G015082P04AtanSeries.hi = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanSeries_exact : atser q11EdgeS002G015082P04AtanRatio = q11EdgeS002G015082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P04AtanRatio q11EdgeS002G015082P04AtanDown q11EdgeS002G015082P04AtanUp q11EdgeS002G015082P04AtanH0 q11EdgeS002G015082P04AtanP6 q11EdgeS002G015082P04AtanSeries
    q11EdgeS002G015082P04AtanDown_exact q11EdgeS002G015082P04AtanUp_exact q11EdgeS002G015082P04AtanH0_exact q11EdgeS002G015082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P04AtanDown = N3.frac (111870037387) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P04AtanUp = N3.frac (27967509347) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082P04AtanH0 = N3.frac (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5d3b7248476b16d
  have hBridge7 : q11EdgeS002G015082P04AtanP6 = N3.frac (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aa75bfff7c78624
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111870037387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111870037387 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (111870037387 : Int) * (8916811108707312465246410440557928498702420264605675757039695937297143805471087916970823355085616346169949743907880413513213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (997523992103903966727407074152762602289112535988823379752430312948543485246366060419089960521600677231970612106885657343648158328494431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanH0) = N3.frac (997523992103903966727407074152762602289112535988823379752430312948543485246366060419089960521600677231970612106885657343648158328494431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111870037387 : Int) * (3842071110341474720415454168323529943896097543268298663595266088113383225805102974899746553872612485021740452412903886426028199156881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (429812638757413379309592229982938285935470444608823421668284553113457417765875532977419569558553568334745081919241852135717376449596559348309947 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanP6) = N3.frac (429812638757413379309592229982938285935470444608823421668284553113457417765875532977419569558553568334745081919241852135717376449596559348309947) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (429812638757413379309592229982938285935470444608823421668284553113457417765875532977419569558553568334745081919241852135717376449596559348309947 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (429812638757413379309592229982938285935470444608823421668284553113457417765875532977419569558553568334745081919241852135717376449596559348309947 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanP6) / (13 : Rat)) = N3.frac (429812638757413379309592229982938285935470444608823421668284553113457417765875532977419569558553568334745081919241852135717376449596559348309947) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((997523992103903966727407074152762602289112535988823379752430312948543485246366060419089960521600677231970612106885657343648158328494431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (429812638757413379309592229982938285935470444608823421668284553113457417765875532977419569558553568334745081919241852135717376449596559348309947 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanH0) - ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanP6) / (13 : Rat))) = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((997523992103903966727407074152762602289112535988823379752430312948543485246366060419089960521600677231970612106885657343648158328494431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (429812638757413379309592229982938285935470444608823421668284553113457417765875532977419569558553568334745081919241852135717376449596559348309947 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15677122626614586093959548705232527468008581695535022432952419983805138484720346914428407769485708735230250785803476242909068891724121313731213559462009298942483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanH0) + ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanP6) / (13 : Rat))) = N3.frac (15677122626614586093959548705232527468008581695535022432952419983805138484720346914428407769485708735230250785803476242909068891724121313731213559462009298942483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27967509347 : Int) * 1099511627776 - (111870037387 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082P04AtanUp - q11EdgeS002G015082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15677122626614586093959548705232527468008581695535022432952419983805138484720346914428407769485708735230250785803476242909068891724121313731213559462009298942483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanH0) + ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P04AtanUp - q11EdgeS002G015082P04AtanDown)) = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082P04AtanSeries.lo = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de4f6730470b09f8
  have hBridge52 : q11EdgeS002G015082P04AtanSeries.hi = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8452da3028dabc8e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanH0) - ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanP6) / (13 : Rat))) = q11EdgeS002G015082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanH0) + ((q11EdgeS002G015082P04AtanDown * q11EdgeS002G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P04AtanUp - q11EdgeS002G015082P04AtanDown)) = q11EdgeS002G015082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c9342135c22fdf2 : q11EdgeS002G015082P04AtanShifted.lo = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_765c24a29d3ed9be : q11EdgeS002G015082P04AtanShifted.hi = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanShifted_exact : atanS q11EdgeS002G015082P04AtanReduced = q11EdgeS002G015082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P04AtanReduced q11EdgeS002G015082P04AtanRatio q11EdgeS002G015082P04AtanIndex q11EdgeS002G015082P04AtanSeries q11EdgeS002G015082P04AtanShifted
    q11EdgeS002G015082P04AtanIndex_exact q11EdgeS002G015082P04AtanRatio_exact q11EdgeS002G015082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P04AtanSeries.lo = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de4f6730470b09f8
  have hBridge5 : q11EdgeS002G015082P04AtanSeries.hi = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8452da3028dabc8e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082P04AtanSeries.lo) = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082P04AtanSeries.hi) = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082P04AtanShifted.lo = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c9342135c22fdf2
  have hBridge17 : q11EdgeS002G015082P04AtanShifted.hi = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765c24a29d3ed9be
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082P04AtanSeries.lo) = q11EdgeS002G015082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082P04AtanSeries.hi) = q11EdgeS002G015082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd8b907fd0a8348d : q11EdgeS002G015082P04AtanPositive.lo = N3.frac (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3e8486e6b249c0f : q11EdgeS002G015082P04AtanPositive.hi = N3.frac (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P04AtanPositive_exact : atanP q11EdgeS002G015082P04AtanMagnitude = q11EdgeS002G015082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P04AtanMagnitude q11EdgeS002G015082P04AtanReduced q11EdgeS002G015082P04AtanShifted q11EdgeS002G015082P04AtanPositive
    q11EdgeS002G015082P04AtanReduced_exact q11EdgeS002G015082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P04AtanMagnitude = N3.frac (8257764557955300398179) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (8257764557955300398179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7417576599505300398178 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P04AtanShifted.lo = N3.frac (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c9342135c22fdf2
  have hBridge24 : q11EdgeS002G015082P04AtanShifted.hi = N3.frac (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765c24a29d3ed9be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15677122626755205257408532575295111515224614871777468036288763609295589209966671784403544111844027923642745781644370647021432653052446767795687100273631139920403 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P04AtanShifted.hi) = N3.frac (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15677122626611607492372959830513911993854799933213489622771280837492977272767270654523290252042175217613210009574916459491368545688820792312417855305725511009773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P04AtanShifted.lo) = N3.frac (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P04AtanPositive.lo = N3.frac (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8b907fd0a8348d
  have hBridge46 : q11EdgeS002G015082P04AtanPositive.hi = N3.frac (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3e8486e6b249c0f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P04AtanShifted.hi) = q11EdgeS002G015082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P04AtanShifted.lo) = q11EdgeS002G015082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P04AtanValue_exact : atanI q11EdgeS002G015082P04AtanArgument = q11EdgeS002G015082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P04AtanArgument q11EdgeS002G015082P04AtanMagnitude q11EdgeS002G015082P04AtanPositive q11EdgeS002G015082P04AtanValue
    q11EdgeS002G015082P04AtanMagnitude_exact q11EdgeS002G015082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P04AtanArgument = N3.frac (8257764557955300398179) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (8257764557955300398179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8257764557955300398179 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P04AtanPositive.lo = N3.frac (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8b907fd0a8348d
  have hBridge10 : q11EdgeS002G015082P04AtanPositive.hi = N3.frac (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3e8486e6b249c0f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1615622438105 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2808382136134205846528954961664436886802994118348802518725893199132722372836884794772307197391825062332443431882487552712004696394560601286611831671707285440112748749737951232 rfl
  have hInt13 : (4333257211606344891186233958130469684763102618241069225069973541268063980878774746254990993314925057813304722086541698765212487130100129107290369945313459334975918425188968057 : Int) * 1099511627776 < ((1615622438105 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140615462519428364165927636207547189428978700931394550119603994385084564344086511722030828784581992844790381848031315260199130027627549315131838833561552959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P04AtanPositive.lo) = N3.frac (1615622438105) 1099511627776 := root129_rdn_cert (1615622438105 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1615622438107 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2870847955091671914483756235286010757261470104341606283907095077872783000426272819897492922249643058269190593847913707157186185005256394471779674337604789945878453218101428223 rfl
  have hInt17 : (4333257211609083801209134249025600944831961990233190574541966740703107314268339930775288727414164812455775797518431084724884363812957625628457641460998039555426767820195780999 : Int) * 1099511627776 ≤ (1615622438107 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78149643561962296211126362585973318970502714938590784938402115645023936754698486596845103926763996908043219882605160815017641416931756129963996167664048454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G015082P04AtanPositive.hi) = N3.frac (1615622438107) 1099511627776 := root129_rup_cert (1615622438107 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P04AtanValue.lo = N3.frac (1615622438105) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082P04AtanValue.hi = N3.frac (1615622438107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615622438105 : Int) * 1099511627776 = (1615622438105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P04AtanPositive.lo) = q11EdgeS002G015082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615622438107 : Int) * 1099511627776 = (1615622438107 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P04AtanPositive.hi) = q11EdgeS002G015082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P04 : EV := ⟨⟨((-157588960175 : Rat) / 274877906944), ((-630355839191 : Rat) / 1099511627776)⟩, ⟨((1102800104605 : Rat) / 2199023255552), ((137850013305 : Rat) / 274877906944)⟩, ⟨((1615622438105 : Rat) / 1099511627776), ((1615622438107 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082P04AtU_exact : edge q11EdgeS002G015082P04U q11EdgeS002G015082Y = q11EdgeS002G015082P04 := by
  refine q11Edge082_exact q11EdgeS002G015082P04U q11EdgeS002G015082Y q11EdgeS002G015082P04LogArgument q11EdgeS002G015082P04AtanArgument q11EdgeS002G015082P04LogValue q11EdgeS002G015082P04AtanValue q11EdgeS002G015082P04
    q11EdgeS002G015082P04LogArgument_exact q11EdgeS002G015082P04AtanArgument_exact q11EdgeS002G015082P04LogValue_exact q11EdgeS002G015082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P04U = N3.frac (8257764557955300398179) (5026922286208286605000) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (5026922286208286605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5026922286208286604999 rfl
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (8257764557955300398179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8257764557955300398179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P04LogValue.lo = N3.frac (1102800104605) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082P04LogValue.hi = N3.frac (137850013305) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1102800104605 : Int) * (2199023255552 : Int) = (1102800104605 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.lo) = N3.frac (1102800104605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (137850013305 : Int) * (274877906944 : Int) = (137850013305 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.hi) = N3.frac (137850013305) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P04AtanValue.lo = N3.frac (1615622438105) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082P04AtanValue.hi = N3.frac (1615622438107) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1102800104605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1096223150947 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1096223150947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (181218344446305723280114319360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8257764557955300398179 : Int) * (-1096223150947 : Int) * (181218344446305723280114319360000 : Int) = (-148399224319675737673306674113533 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.lo) - (1 : Rat))) = N3.frac (-148399224319675737673306674113533) (181218344446305723280114319360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1615622438105 : Int) * (8636186727519257125067948032 : Int) = (2120978934214767869901953125 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.lo) = N3.frac (2120978934214767869901953125) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (181218344446305723280114319360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-148399224319675737673306674113533 : Int) * 8636186727519257125067948032 + (2120978934214767869901953125 : Int) * 181218344446305723280114319360000) * (11054319011224649120086973480960000 : Int) = (-6337499647705317124597207120925513 : Int) * 181218344446305723280114319360000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.lo)) = N3.frac (-6337499647705317124597207120925513) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((137850013305 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-137027893639 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.hi) - (1 : Rat)) = N3.frac (-137027893639) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8257764557955300398179 : Int) * (-137027893639 : Int) * (1381789876403081140010871685120000 : Int) = (-1131544083543402754277966361283381 : Int) * 5026922286208286605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1131544083543402754277966361283381) (1381789876403081140010871685120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1615622438107 : Int) * (8636186727519257125067948032 : Int) = (2120978934217393457272109375 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.hi) = N3.frac (2120978934217393457272109375) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1131544083543402754277966361283381 : Int) * 8636186727519257125067948032 + (2120978934217393457272109375 : Int) * 1381789876403081140010871685120000) * (1381789876403081140010871685120000 : Int) = (-792187454068619801114428861283381 : Int) * 1381789876403081140010871685120000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.hi)) = N3.frac (-792187454068619801114428861283381) (1381789876403081140010871685120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11054319011224649120086973480960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-630355840700 : Int) * 11054319011224649120086973480960000 ≤ (-6337499647705317124597207120925513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8206657818776415836916972794150912 rfl
  have hInt80 : (-6337499647705317124597207120925513 : Int) * 1099511627776 < ((-630355840700 : Int)+1) * 11054319011224649120086973480960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2847661192448233283170000686809087 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.lo))) = N3.frac (-630355840700) 1099511627776 := root129_rdn_cert (-630355840700 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1381789876403081140010871685120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-630355839191 : Int)-1) * 1381789876403081140010871685120000 < (-792187454068619801114428861283381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360778941030012967004431496249343 rfl
  have hInt84 : (-792187454068619801114428861283381 : Int) * 1099511627776 ≤ (-630355839191 : Int) * 1381789876403081140010871685120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1021010935373068173006440188870656 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.hi))) = N3.frac (-630355839191) 1099511627776 := root129_rup_cert (-630355839191 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P04.g.lo = N3.frac (-157588960175) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-630355840700 : Int) * 274877906944 = (-157588960175 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.lo))) = q11EdgeS002G015082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P04.g.hi = N3.frac (-630355839191) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-630355839191 : Int) * 1099511627776 = (-630355839191 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P04AtanValue.hi))) = q11EdgeS002G015082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P04.l.lo = N3.frac (1102800104605) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1102800104605 : Int) * 2199023255552 = (1102800104605 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.lo) = q11EdgeS002G015082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P04.l.hi = N3.frac (137850013305) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (137850013305 : Int) * 274877906944 = (137850013305 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P04LogValue.hi) = q11EdgeS002G015082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P04.a.lo = N3.frac (1615622438105) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1615622438105 : Int) * 1099511627776 = (1615622438105 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082P04AtanValue.lo = q11EdgeS002G015082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P04.a.hi = N3.frac (1615622438107) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1615622438107 : Int) * 1099511627776 = (1615622438107 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082P04AtanValue.hi = q11EdgeS002G015082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P04_exact : edge (q11EdgeS002G015082X - pinnedEdge 4) q11EdgeS002G015082Y = q11EdgeS002G015082P04 := by
  rw [q11EdgeS002G015082P04U_exact]
  exact q11EdgeS002G015082P04AtU_exact

end Li2Lean.P0.Q11Data
end
