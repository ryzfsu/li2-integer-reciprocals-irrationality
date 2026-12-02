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
def q11EdgeS002G015082F02U : Rat := ((24595261988132231864429 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082F02LogArgument : Rat := ((605632828070386645768005891315674369435496041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082F02AtanArgument : Rat := ((24595261988132231864429 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082F02U_exact : q11EdgeS002G015082X + frequencyEdge 2 = q11EdgeS002G015082F02U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 2 + (5 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (24595261988132231864429 : Int) * 5026922286208286605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G015082X + frequencyEdge 2) = N3.frac (24595261988132231864429) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082F02U = N3.frac (24595261988132231864429) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24595261988132231864429 : Int) * 5026922286208286605000 = (24595261988132231864429 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X + frequencyEdge 2) = q11EdgeS002G015082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082F02LogArgument_exact : q11EdgeS002G015082F02U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082F02LogArgument := by
  have hBridge1 : q11EdgeS002G015082F02U = N3.frac (24595261988132231864429) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24595261988132231864429 : Int) * (24595261988132231864429 : Int) * (25269947671577546949142941369822426025000000 : Int) = (604926912264862266841603391315674369435496041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082F02U * q11EdgeS002G015082F02U) = N3.frac (604926912264862266841603391315674369435496041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02U ^ 2) = (q11EdgeS002G015082F02U * q11EdgeS002G015082F02U) := pow_two q11EdgeS002G015082F02U
  have hBridge8 : (q11EdgeS002G015082F02U ^ 2) = N3.frac (604926912264862266841603391315674369435496041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((604926912264862266841603391315674369435496041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (605632828070386645768005891315674369435496041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082F02U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (605632828070386645768005891315674369435496041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082F02LogArgument = N3.frac (605632828070386645768005891315674369435496041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (605632828070386645768005891315674369435496041 : Int) * 25269947671577546949142941369822426025000000 = (605632828070386645768005891315674369435496041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082F02U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082F02AtanArgument_exact : q11EdgeS002G015082F02U / q11EdgeS002G015082Y = q11EdgeS002G015082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G015082F02U = N3.frac (24595261988132231864429) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24595261988132231864429 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (24595261988132231864429 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082F02U / q11EdgeS002G015082Y) = N3.frac (24595261988132231864429) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082F02AtanArgument = N3.frac (24595261988132231864429) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24595261988132231864429 : Int) * 840187958450000000000 = (24595261988132231864429 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082F02U / q11EdgeS002G015082Y) = q11EdgeS002G015082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082F02LogK : Int := 5
def q11EdgeS002G015082F02LogDown : Rat := ((205870880601 : Rat) / 274877906944)
def q11EdgeS002G015082F02LogUp : Rat := ((823483522405 : Rat) / 1099511627776)
def q11EdgeS002G015082F02LogY : Rat := ((-69007026343 : Rat) / 480748787545)
theorem q11EdgeS002G015082F02LogK_exact : logRed q11EdgeS002G015082F02LogArgument = q11EdgeS002G015082F02LogK := by
  have hBridge1 : q11EdgeS002G015082F02LogArgument = N3.frac (605632828070386645768005891315674369435496041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4225339071360886103784093157290276848518439 : Int) * 605632828070386645768005891315674369435496041 + (101266693726589808183329772006462193449814076 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082F02LogArgument.num = (605632828070386645768005891315674369435496041 : Int) ∧ q11EdgeS002G015082F02LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (-4225339071360886103784093157290276848518439) (101266693726589808183329772006462193449814076) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 605632828070386645768005891315674369435496041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (605632828070386645768005891315674369435496041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 605632828070386645768005891315674369435496041 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404319162745240751186287061917158816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (605632828070386645768005891315674369435496041 : Int) * 1 * (404319162745240751186287061917158816400000000 : Int) = (605632828070386645768005891315674369435496041 : Int) * 25269947671577546949142941369822426025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082F02LogArgument / pow2z (4 : Int)) = N3.frac (605632828070386645768005891315674369435496041) (404319162745240751186287061917158816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (404319162745240751186287061917158816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404319162745240751186287061917158816399999999 rfl
  have hInt41 : (4 : Int) * 404319162745240751186287061917158816400000000 < (605632828070386645768005891315674369435496041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199621833230196932558869426278387842706488122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G015082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 605632828070386645768005891315674369435496041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G015082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G015082F02LogDown_exact : rdn (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK) = q11EdgeS002G015082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogArgument = N3.frac (605632828070386645768005891315674369435496041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (808638325490481502372574123834317632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (605632828070386645768005891315674369435496041 : Int) * 1 * (808638325490481502372574123834317632800000000 : Int) = (605632828070386645768005891315674369435496041 : Int) * 25269947671577546949142941369822426025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK) = N3.frac (605632828070386645768005891315674369435496041) (808638325490481502372574123834317632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (808638325490481502372574123834317632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823483522404 : Int) * 808638325490481502372574123834317632800000000 ≤ (605632828070386645768005891315674369435496041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479197442299636562386893447273589022713634816 rfl
  have hInt18 : (605632828070386645768005891315674369435496041 : Int) * 1099511627776 < ((823483522404 : Int)+1) * 808638325490481502372574123834317632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329440883190844939985680676560728610086365183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK)) = N3.frac (823483522404) 1099511627776 := root129_rdn_cert (823483522404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F02LogDown = N3.frac (205870880601) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823483522404 : Int) * 274877906944 = (205870880601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK)) = q11EdgeS002G015082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F02LogUp_exact : rup (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK) = q11EdgeS002G015082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogArgument = N3.frac (605632828070386645768005891315674369435496041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (808638325490481502372574123834317632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (605632828070386645768005891315674369435496041 : Int) * 1 * (808638325490481502372574123834317632800000000 : Int) = (605632828070386645768005891315674369435496041 : Int) * 25269947671577546949142941369822426025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK) = N3.frac (605632828070386645768005891315674369435496041) (808638325490481502372574123834317632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (808638325490481502372574123834317632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823483522405 : Int)-1) * 808638325490481502372574123834317632800000000 < (605632828070386645768005891315674369435496041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479197442299636562386893447273589022713634815 rfl
  have hInt18 : (605632828070386645768005891315674369435496041 : Int) * 1099511627776 ≤ (823483522405 : Int) * 808638325490481502372574123834317632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329440883190844939985680676560728610086365184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK)) = N3.frac (823483522405) 1099511627776 := root129_rup_cert (823483522405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F02LogUp = N3.frac (823483522405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823483522405 : Int) * 1099511627776 = (823483522405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082F02LogArgument / pow2z q11EdgeS002G015082F02LogK)) = q11EdgeS002G015082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F02LogY_exact : logCoordinate q11EdgeS002G015082F02LogDown = q11EdgeS002G015082F02LogY := by
  have hBridge1 : q11EdgeS002G015082F02LogDown = N3.frac (205870880601) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((205870880601 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-69007026343 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082F02LogDown - (1 : Rat)) = N3.frac (-69007026343) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((205870880601 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (480748787545 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082F02LogDown + (1 : Rat)) = N3.frac (480748787545) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-69007026343 : Int) * 274877906944 * (480748787545 : Int) = (-69007026343 : Int) * 274877906944 * (480748787545 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082F02LogDown - (1 : Rat)) / (q11EdgeS002G015082F02LogDown + (1 : Rat))) = N3.frac (-69007026343) (480748787545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082F02LogDown = ((q11EdgeS002G015082F02LogDown - (1 : Rat)) / (q11EdgeS002G015082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082F02LogDown = N3.frac (-69007026343) (480748787545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt23 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-69007026343 : Int) * 480748787545 = (-69007026343 : Int) * 480748787545 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082F02LogDown = q11EdgeS002G015082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082F02LogH0 : Rat := ((460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612 : Rat) / 456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125)
def q11EdgeS002G015082F02LogH1 : Rat := ((667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463 : Rat) / 1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125)
def q11EdgeS002G015082F02LogH2 : Rat := ((1736680887851958211207283208497445432540658539035625847133598312846175712 : Rat) / 8555441386964479078333007981046987885794077482129699446210541321931453125)
def q11EdgeS002G015082F02LogH3 : Rat := ((5374374923316194830428075140230139444575979214863 : Rat) / 37017409651288205359441238420158841314719347983125)
def q11EdgeS002G015082F02LogH4 : Rat := ((2585171091148194481980116 : Rat) / 22880820275872767165575475)
def q11EdgeS002G015082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F02LogP1 : Rat := ((4761969684703495953649 : Rat) / 231119396725987547127025)
def q11EdgeS002G015082F02LogP2 : Rat := ((22676355278035112664681320910632515956415201 : Rat) / 53416175542984423318097025137314345331485350625)
def q11EdgeS002G015082F02LogP3 : Rat := ((107984116393569321778341753824454457663797879395313005146895018449 : Rat) / 12345514266904010214044744561395364914565768372481528782410593538140625)
def q11EdgeS002G015082F02LogP4 : Rat := ((514217088695670911802143064138887861934236747615331367988839654601425656451066703870401 : Rat) / 2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625)
def q11EdgeS002G015082F02LogP5 : Rat := ((2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249 : Rat) / 659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625)
def q11EdgeS002G015082F02LogP6 : Rat := ((11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601 : Rat) / 152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625)
theorem q11EdgeS002G015082F02LogH6_exact : hsum (q11EdgeS002G015082F02LogY ^ 2) 6 0 = q11EdgeS002G015082F02LogH6 := by
  have hBridge1 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt2 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge6 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge8 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082F02LogH5_exact : hsum (q11EdgeS002G015082F02LogY ^ 2) 5 1 = q11EdgeS002G015082F02LogH5 := by
  have hBridge1 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt2 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge6 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge8 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4761969684703495953649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231119396725987547127025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH6)) = q11EdgeS002G015082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 5 0 q11EdgeS002G015082F02LogH6 q11EdgeS002G015082F02LogH5 q11EdgeS002G015082F02LogH6_exact hBridge32
theorem q11EdgeS002G015082F02LogH4_exact : hsum (q11EdgeS002G015082F02LogY ^ 2) 4 2 = q11EdgeS002G015082F02LogH4 := by
  have hBridge1 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt2 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge6 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge8 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogH4 = N3.frac (2585171091148194481980116) (22880820275872767165575475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2542313363985863018397275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4761969684703495953649 : Int) * (1 : Int) * (2542313363985863018397275 : Int) = (4761969684703495953649 : Int) * 231119396725987547127025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH5) = N3.frac (4761969684703495953649) (2542313363985863018397275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2542313363985863018397275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22880820275872767165575475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2542313363985863018397275 + (4761969684703495953649 : Int) * 9) * (22880820275872767165575475 : Int) = (2585171091148194481980116 : Int) * 9 * 2542313363985863018397275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH5)) = N3.frac (2585171091148194481980116) (22880820275872767165575475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22880820275872767165575475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22880820275872767165575475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2585171091148194481980116 : Int) * 22880820275872767165575475 = (2585171091148194481980116 : Int) * 22880820275872767165575475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH5)) = q11EdgeS002G015082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 4 1 q11EdgeS002G015082F02LogH5 q11EdgeS002G015082F02LogH4 q11EdgeS002G015082F02LogH5_exact hBridge32
theorem q11EdgeS002G015082F02LogH3_exact : hsum (q11EdgeS002G015082F02LogY ^ 2) 3 3 = q11EdgeS002G015082F02LogH3 := by
  have hBridge1 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt2 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge6 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge8 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogH3 = N3.frac (5374374923316194830428075140230139444575979214863) (37017409651288205359441238420158841314719347983125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F02LogH4 = N3.frac (2585171091148194481980116) (22880820275872767165575475) := rfl
  have hInt19 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22880820275872767165575475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5288201378755457908491605488594120187817049711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4761969684703495953649 : Int) * (2585171091148194481980116 : Int) * (5288201378755457908491605488594120187817049711875 : Int) = (12310506365819560276638521662288465251275643284 : Int) * 231119396725987547127025 * 22880820275872767165575475 := rfl
  have hBridge23 : ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH4) = N3.frac (12310506365819560276638521662288465251275643284) (5288201378755457908491605488594120187817049711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5288201378755457908491605488594120187817049711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37017409651288205359441238420158841314719347983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5288201378755457908491605488594120187817049711875 + (12310506365819560276638521662288465251275643284 : Int) * 7) * (37017409651288205359441238420158841314719347983125 : Int) = (5374374923316194830428075140230139444575979214863 : Int) * 7 * 5288201378755457908491605488594120187817049711875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH4)) = N3.frac (5374374923316194830428075140230139444575979214863) (37017409651288205359441238420158841314719347983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37017409651288205359441238420158841314719347983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37017409651288205359441238420158841314719347983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5374374923316194830428075140230139444575979214863 : Int) * 37017409651288205359441238420158841314719347983125 = (5374374923316194830428075140230139444575979214863 : Int) * 37017409651288205359441238420158841314719347983125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH4)) = q11EdgeS002G015082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 3 2 q11EdgeS002G015082F02LogH4 q11EdgeS002G015082F02LogH3 q11EdgeS002G015082F02LogH4_exact hBridge32
theorem q11EdgeS002G015082F02LogH2_exact : hsum (q11EdgeS002G015082F02LogY ^ 2) 2 4 = q11EdgeS002G015082F02LogH2 := by
  have hBridge1 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt2 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge6 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge8 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogH2 = N3.frac (1736680887851958211207283208497445432540658539035625847133598312846175712) (8555441386964479078333007981046987885794077482129699446210541321931453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F02LogH3 = N3.frac (5374374923316194830428075140230139444575979214863) (37017409651288205359441238420158841314719347983125) := rfl
  have hInt19 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37017409651288205359441238420158841314719347983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4761969684703495953649 : Int) * (5374374923316194830428075140230139444575979214863 : Int) * (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) = (25592610459062395540681612288047855381843042609685957891490048459885087 : Int) * 231119396725987547127025 * 37017409651288205359441238420158841314719347983125 := rfl
  have hBridge23 : ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH3) = N3.frac (25592610459062395540681612288047855381843042609685957891490048459885087) (8555441386964479078333007981046987885794077482129699446210541321931453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8555441386964479078333007981046987885794077482129699446210541321931453125 + (25592610459062395540681612288047855381843042609685957891490048459885087 : Int) * 5) * (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) = (1736680887851958211207283208497445432540658539035625847133598312846175712 : Int) * 5 * 8555441386964479078333007981046987885794077482129699446210541321931453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH3)) = N3.frac (1736680887851958211207283208497445432540658539035625847133598312846175712) (8555441386964479078333007981046987885794077482129699446210541321931453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1736680887851958211207283208497445432540658539035625847133598312846175712 : Int) * 8555441386964479078333007981046987885794077482129699446210541321931453125 = (1736680887851958211207283208497445432540658539035625847133598312846175712 : Int) * 8555441386964479078333007981046987885794077482129699446210541321931453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH3)) = q11EdgeS002G015082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 2 3 q11EdgeS002G015082F02LogH3 q11EdgeS002G015082F02LogH2 q11EdgeS002G015082F02LogH3_exact hBridge32
theorem q11EdgeS002G015082F02LogH1_exact : hsum (q11EdgeS002G015082F02LogY ^ 2) 1 5 = q11EdgeS002G015082F02LogH1 := by
  have hBridge1 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt2 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge6 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge8 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogH1 = N3.frac (667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463) (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F02LogH2 = N3.frac (1736680887851958211207283208497445432540658539035625847133598312846175712) (8555441386964479078333007981046987885794077482129699446210541321931453125) := rfl
  have hInt19 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8555441386964479078333007981046987885794077482129699446210541321931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4761969684703495953649 : Int) * (1736680887851958211207283208497445432540658539035625847133598312846175712 : Int) * (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) = (8270021739954976859187357039792450201579217935228910755902356161721840734085732837956061573088 : Int) * 231119396725987547127025 * 8555441386964479078333007981046987885794077482129699446210541321931453125 := rfl
  have hBridge23 : ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH2) = N3.frac (8270021739954976859187357039792450201579217935228910755902356161721840734085732837956061573088) (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 + (8270021739954976859187357039792450201579217935228910755902356161721840734085732837956061573088 : Int) * 3) * (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) = (667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463 : Int) * 3 * 1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH2)) = N3.frac (667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463) (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463 : Int) * 1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 = (667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463 : Int) * 1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH2)) = q11EdgeS002G015082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 1 4 q11EdgeS002G015082F02LogH2 q11EdgeS002G015082F02LogH1 q11EdgeS002G015082F02LogH2_exact hBridge32
theorem q11EdgeS002G015082F02LogH0_exact : hsum (q11EdgeS002G015082F02LogY ^ 2) 0 6 = q11EdgeS002G015082F02LogH0 := by
  have hBridge1 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt2 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge6 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge8 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F02LogH0 = N3.frac (460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612) (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F02LogH1 = N3.frac (667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463) (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125) := rfl
  have hInt19 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4761969684703495953649 : Int) * (667379505766547171909299482317700302201919129197185252169897132204059644620205555432148464307463 : Int) * (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) = (3178040974652699595843055929938059479127809926746790021317494839696052458999357717777640045652441877162621521532782487 : Int) * 231119396725987547127025 * 1977328452079776585150336375833723556001019733785869024241984328127013411658359467782577208203125 := rfl
  have hBridge23 : ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH1) = N3.frac (3178040974652699595843055929938059479127809926746790021317494839696052458999357717777640045652441877162621521532782487) (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 + (3178040974652699595843055929938059479127809926746790021317494839696052458999357717777640045652441877162621521532782487 : Int) * 1) * (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) = (460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612 : Int) * 1 * 456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH1)) = N3.frac (460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612) (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612 : Int) * 456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 = (460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612 : Int) * 456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F02LogY ^ 2) * q11EdgeS002G015082F02LogH1)) = q11EdgeS002G015082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 0 5 q11EdgeS002G015082F02LogH1 q11EdgeS002G015082F02LogH0 q11EdgeS002G015082F02LogH1_exact hBridge32
theorem q11EdgeS002G015082F02LogP0_exact : (q11EdgeS002G015082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F02LogP0 := by
  have hBridge1 : q11EdgeS002G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082F02LogP1_exact : (q11EdgeS002G015082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F02LogP1 := by
  have hBridge1 : q11EdgeS002G015082F02LogP1 = N3.frac (4761969684703495953649) (231119396725987547127025) := rfl
  have hBridge2 : q11EdgeS002G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt4 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge8 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge10 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4761969684703495953649 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 1 * 231119396725987547127025 := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogP0 * (q11EdgeS002G015082F02LogY ^ 2)) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4761969684703495953649 : Int) * 231119396725987547127025 = (4761969684703495953649 : Int) * 231119396725987547127025 := rfl
  have hBridge19 : (q11EdgeS002G015082F02LogP0 * (q11EdgeS002G015082F02LogY ^ 2)) = q11EdgeS002G015082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 0 q11EdgeS002G015082F02LogP0 q11EdgeS002G015082F02LogP1 q11EdgeS002G015082F02LogP0_exact hBridge19
theorem q11EdgeS002G015082F02LogP2_exact : (q11EdgeS002G015082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F02LogP2 := by
  have hBridge1 : q11EdgeS002G015082F02LogP2 = N3.frac (22676355278035112664681320910632515956415201) (53416175542984423318097025137314345331485350625) := rfl
  have hBridge2 : q11EdgeS002G015082F02LogP1 = N3.frac (4761969684703495953649) (231119396725987547127025) := rfl
  have hBridge3 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt4 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge8 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge10 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge9.trans hBridge8
  have hInt11 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53416175542984423318097025137314345331485350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4761969684703495953649 : Int) * (4761969684703495953649 : Int) * (53416175542984423318097025137314345331485350625 : Int) = (22676355278035112664681320910632515956415201 : Int) * 231119396725987547127025 * 231119396725987547127025 := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogP1 * (q11EdgeS002G015082F02LogY ^ 2)) = N3.frac (22676355278035112664681320910632515956415201) (53416175542984423318097025137314345331485350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53416175542984423318097025137314345331485350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53416175542984423318097025137314345331485350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22676355278035112664681320910632515956415201 : Int) * 53416175542984423318097025137314345331485350625 = (22676355278035112664681320910632515956415201 : Int) * 53416175542984423318097025137314345331485350625 := rfl
  have hBridge19 : (q11EdgeS002G015082F02LogP1 * (q11EdgeS002G015082F02LogY ^ 2)) = q11EdgeS002G015082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 1 q11EdgeS002G015082F02LogP1 q11EdgeS002G015082F02LogP2 q11EdgeS002G015082F02LogP1_exact hBridge19
theorem q11EdgeS002G015082F02LogP3_exact : (q11EdgeS002G015082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F02LogP3 := by
  have hBridge1 : q11EdgeS002G015082F02LogP3 = N3.frac (107984116393569321778341753824454457663797879395313005146895018449) (12345514266904010214044744561395364914565768372481528782410593538140625) := rfl
  have hBridge2 : q11EdgeS002G015082F02LogP2 = N3.frac (22676355278035112664681320910632515956415201) (53416175542984423318097025137314345331485350625) := rfl
  have hBridge3 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt4 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge8 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge10 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge9.trans hBridge8
  have hInt11 : (53416175542984423318097025137314345331485350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12345514266904010214044744561395364914565768372481528782410593538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22676355278035112664681320910632515956415201 : Int) * (4761969684703495953649 : Int) * (12345514266904010214044744561395364914565768372481528782410593538140625 : Int) = (107984116393569321778341753824454457663797879395313005146895018449 : Int) * 53416175542984423318097025137314345331485350625 * 231119396725987547127025 := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogP2 * (q11EdgeS002G015082F02LogY ^ 2)) = N3.frac (107984116393569321778341753824454457663797879395313005146895018449) (12345514266904010214044744561395364914565768372481528782410593538140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12345514266904010214044744561395364914565768372481528782410593538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12345514266904010214044744561395364914565768372481528782410593538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107984116393569321778341753824454457663797879395313005146895018449 : Int) * 12345514266904010214044744561395364914565768372481528782410593538140625 = (107984116393569321778341753824454457663797879395313005146895018449 : Int) * 12345514266904010214044744561395364914565768372481528782410593538140625 := rfl
  have hBridge19 : (q11EdgeS002G015082F02LogP2 * (q11EdgeS002G015082F02LogY ^ 2)) = q11EdgeS002G015082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 2 q11EdgeS002G015082F02LogP2 q11EdgeS002G015082F02LogP3 q11EdgeS002G015082F02LogP2_exact hBridge19
theorem q11EdgeS002G015082F02LogP4_exact : (q11EdgeS002G015082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F02LogP4 := by
  have hBridge1 : q11EdgeS002G015082F02LogP4 = N3.frac (514217088695670911802143064138887861934236747615331367988839654601425656451066703870401) (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625) := rfl
  have hBridge2 : q11EdgeS002G015082F02LogP3 = N3.frac (107984116393569321778341753824454457663797879395313005146895018449) (12345514266904010214044744561395364914565768372481528782410593538140625) := rfl
  have hBridge3 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt4 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge8 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge10 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge9.trans hBridge8
  have hInt11 : (12345514266904010214044744561395364914565768372481528782410593538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107984116393569321778341753824454457663797879395313005146895018449 : Int) * (4761969684703495953649 : Int) * (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 : Int) = (514217088695670911802143064138887861934236747615331367988839654601425656451066703870401 : Int) * 12345514266904010214044744561395364914565768372481528782410593538140625 * 231119396725987547127025 := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogP3 * (q11EdgeS002G015082F02LogY ^ 2)) = N3.frac (514217088695670911802143064138887861934236747615331367988839654601425656451066703870401) (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (514217088695670911802143064138887861934236747615331367988839654601425656451066703870401 : Int) * 2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 = (514217088695670911802143064138887861934236747615331367988839654601425656451066703870401 : Int) * 2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 := rfl
  have hBridge19 : (q11EdgeS002G015082F02LogP3 * (q11EdgeS002G015082F02LogY ^ 2)) = q11EdgeS002G015082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 3 q11EdgeS002G015082F02LogP3 q11EdgeS002G015082F02LogP4 q11EdgeS002G015082F02LogP3_exact hBridge19
theorem q11EdgeS002G015082F02LogP5_exact : (q11EdgeS002G015082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F02LogP5 := by
  have hBridge1 : q11EdgeS002G015082F02LogP5 = N3.frac (2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249) (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625) := rfl
  have hBridge2 : q11EdgeS002G015082F02LogP4 = N3.frac (514217088695670911802143064138887861934236747615331367988839654601425656451066703870401) (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625) := rfl
  have hBridge3 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt4 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge8 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge10 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge9.trans hBridge8
  have hInt11 : (2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (514217088695670911802143064138887861934236747615331367988839654601425656451066703870401 : Int) * (4761969684703495953649 : Int) * (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 : Int) = (2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249 : Int) * 2853287809638927251299186689514752606062077537930546932528115913603193956216968928979187890625 * 231119396725987547127025 := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogP4 * (q11EdgeS002G015082F02LogY ^ 2)) = N3.frac (2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249) (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249 : Int) * 659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 = (2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249 : Int) * 659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 := rfl
  have hBridge19 : (q11EdgeS002G015082F02LogP4 * (q11EdgeS002G015082F02LogY ^ 2)) = q11EdgeS002G015082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 4 q11EdgeS002G015082F02LogP4 q11EdgeS002G015082F02LogP5 q11EdgeS002G015082F02LogP4_exact hBridge19
theorem q11EdgeS002G015082F02LogP6_exact : (q11EdgeS002G015082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F02LogP6 := by
  have hBridge1 : q11EdgeS002G015082F02LogP6 = N3.frac (11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601) (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625) := rfl
  have hBridge2 : q11EdgeS002G015082F02LogP5 = N3.frac (2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249) (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625) := rfl
  have hBridge3 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hInt4 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge8 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge10 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge9.trans hBridge8
  have hInt11 : (659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2448686187725273625237016503296369568114730883240663794463690152885472583202556386472674046665902830799043249 : Int) * (4761969684703495953649 : Int) * (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 : Int) = (11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601 : Int) * 659450157249363262575414877873422997314638353094151548266583526140047475584546939381065186665042371470529388681640625 * 231119396725987547127025 := rfl
  have hBridge15 : (q11EdgeS002G015082F02LogP5 * (q11EdgeS002G015082F02LogY ^ 2)) = N3.frac (11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601) (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601 : Int) * 152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 = (11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601 : Int) * 152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 := rfl
  have hBridge19 : (q11EdgeS002G015082F02LogP5 * (q11EdgeS002G015082F02LogY ^ 2)) = q11EdgeS002G015082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02LogY ^ 2) 5 q11EdgeS002G015082F02LogP5 q11EdgeS002G015082F02LogP6 q11EdgeS002G015082F02LogP5_exact hBridge19
def q11EdgeS002G015082F02LogPositive : QI := ⟨((109149139741 : Rat) / 34359738368), ((873193117941 : Rat) / 274877906944)⟩
theorem q11EdgeS002G015082F02LogPositive_exact : logPos q11EdgeS002G015082F02LogArgument q11EdgeS002G015082F02LogK = q11EdgeS002G015082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082F02LogArgument q11EdgeS002G015082F02LogK q11EdgeS002G015082F02LogDown q11EdgeS002G015082F02LogUp q11EdgeS002G015082F02LogY q11EdgeS002G015082F02LogH0 q11EdgeS002G015082F02LogP6 q11EdgeS002G015082F02LogPositive
    q11EdgeS002G015082F02LogDown_exact q11EdgeS002G015082F02LogUp_exact q11EdgeS002G015082F02LogY_exact q11EdgeS002G015082F02LogH0_exact q11EdgeS002G015082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F02LogDown = N3.frac (205870880601) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G015082F02LogUp = N3.frac (823483522405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082F02LogY = N3.frac (-69007026343) (480748787545) := rfl
  have hBridge7 : q11EdgeS002G015082F02LogH0 = N3.frac (460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612) (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125) := rfl
  have hBridge8 : q11EdgeS002G015082F02LogP6 = N3.frac (11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601) (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (205870880601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205870880600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (480748787545 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480748787544 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-69007026343 : Int) * 1 < (0 : Int) * 480748787545 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69007026342 rfl
  have hBridge16 : q11EdgeS002G015082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082F02LogY) = N3.frac (69007026343) (480748787545) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-69007026343) (480748787545))
  have hInt18 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-69007026343 : Int) * (460176999948461440560605566296220196618172188620993812970059878454748953039090386708855814404526805306239487877909735612 : Int) * (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 : Int) = (-31755446357886188271085437001435700049358847732678884894464937102814239135820180224376070256001900112217300522257746293153449226916 : Int) * 480748787545 * 456998958973808740964762510366282137139044378694247022948742383615052900580091028991078174358874363429076866356376953125 := rfl
  have hBridge22 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0) = N3.frac (-31755446357886188271085437001435700049358847732678884894464937102814239135820180224376070256001900112217300522257746293153449226916) (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31755446357886188271085437001435700049358847732678884894464937102814239135820180224376070256001900112217300522257746293153449226916 : Int) * (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 : Int) = (-63510892715772376542170874002871400098717695465357769788929874205628478271640360448752140512003800224434601044515492586306898453832 : Int) * 1 * 219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) = N3.frac (-63510892715772376542170874002871400098717695465357769788929874205628478271640360448752140512003800224434601044515492586306898453832) (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73271750806409347890627394776898741418694805660771501490497383685003319377677953355602975136988066193668540752374757890641984389755981197480260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69007026343 : Int) * (11660569393299926748804375510310580309264552361210999531022882394471966195831557287681587408272919788493186688787404935132050365601 : Int) * (73271750806409347890627394776898741418694805660771501490497383685003319377677953355602975136988066193668540752374757890641984389755981197480260009765625 : Int) = (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143 : Int) * 480748787545 * 152411722514330460745015449557162005715141851301268478356672510919131660600011453234507553992396135297607411363429438455500336876582275390625 := rfl
  have hBridge32 : ((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) = N3.frac (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143) (73271750806409347890627394776898741418694805660771501490497383685003319377677953355602975136988066193668540752374757890641984389755981197480260009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (480748787545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-69007026343 : Int) * (-69007026343 : Int) * (231119396725987547127025 : Int) = (4761969684703495953649 : Int) * 480748787545 * 480748787545 := rfl
  have hBridge37 : (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) = N3.frac (4761969684703495953649) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082F02LogY ^ 2) = (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogY) := pow_two q11EdgeS002G015082F02LogY
  have hBridge39 : (q11EdgeS002G015082F02LogY ^ 2) = N3.frac (4761969684703495953649) (231119396725987547127025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231119396725987547127025 - (4761969684703495953649 : Int) * 1) * (231119396725987547127025 : Int) = (226357427041284051173376 : Int) * 1 * 231119396725987547127025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2)) = N3.frac (226357427041284051173376) (231119396725987547127025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (73271750806409347890627394776898741418694805660771501490497383685003319377677953355602975136988066193668540752374757890641984389755981197480260009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231119396725987547127025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (71762064207067176813945015004900514986846188286626482003031165210220385980372114741148768044549218386949952334011239980246830011088592751820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226357427041284051173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143 : Int) * 231119396725987547127025 * (71762064207067176813945015004900514986846188286626482003031165210220385980372114741148768044549218386949952334011239980246830011088592751820800000000000 : Int) = (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143 : Int) * 73271750806409347890627394776898741418694805660771501490497383685003319377677953355602975136988066193668540752374757890641984389755981197480260009765625 * (226357427041284051173376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))) = N3.frac (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143) (71762064207067176813945015004900514986846188286626482003031165210220385980372114741148768044549218386949952334011239980246830011088592751820800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (71762064207067176813945015004900514986846188286626482003031165210220385980372114741148768044549218386949952334011239980246830011088592751820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143 : Int) * (35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 : Int) = (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143 : Int) * 1 * 71762064207067176813945015004900514986846188286626482003031165210220385980372114741148768044549218386949952334011239980246830011088592751820800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2)))) = N3.frac (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143) (35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G015082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G015082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G015082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((823483522405 : Int) * 274877906944 - (205870880601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G015082F02LogUp - q11EdgeS002G015082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823483522404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (205870880601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (823483522404 : Int) = (1 : Int) * 1099511627776 * (205870880601 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082F02LogUp - q11EdgeS002G015082F02LogDown) / q11EdgeS002G015082F02LogDown) = N3.frac (1) (823483522404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (184189298131472420489125538512577988466238549935674637141113324039565657349621761168948504647676327193171544323962182615966863695127388063006720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-63510892715772376542170874002871400098717695465357769788929874205628478271640360448752140512003800224434601044515492586306898453832 : Int) * 35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 - (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143 : Int) * 219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125) * (184189298131472420489125538512577988466238549935674637141113324039565657349621761168948504647676327193171544323962182615966863695127388063006720000000000 : Int) = (-53245045427231573580194388454280487965572738863317476330778878626355178853540388551011407986144827143523568690511822753019696314314821777460640033959989 : Int) * 219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 * 35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) = N3.frac (-53245045427231573580194388454280487965572738863317476330778878626355178853540388551011407986144827143523568690511822753019696314314821777460640033959989) (184189298131472420489125538512577988466238549935674637141113324039565657349621761168948504647676327193171544323962182615966863695127388063006720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (184189298131472420489125538512577988466238549935674637141113324039565657349621761168948504647676327193171544323962182615966863695127388063006720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1798723614565160356339116587036894418615610839215572628331184805073883372554900011415512740699964132745815862538693189609051403272728399052800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53245045427231573580194388454280487965572738863317476330778878626355178853540388551011407986144827143523568690511822753019696314314821777460640033959989 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 184189298131472420489125538512577988466238549935674637141113324039565657349621761168948504647676327193171544323962182615966863695127388063006720000000000) * (1798723614565160356339116587036894418615610839215572628331184805073883372554900011415512740699964132745815862538693189609051403272728399052800000000000000000000 : Int) = (5713929863461865055043949923423049794361008790068845848027096046572266043321508616484806404794341814720802786452324232047814927400546308473330641915475211022963 : Int) * 184189298131472420489125538512577988466238549935674637141113324039565657349621761168948504647676327193171544323962182615966863695127388063006720000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) + ((q11EdgeS002G015082F02LogK : Rat) * L2.lo)) = N3.frac (5713929863461865055043949923423049794361008790068845848027096046572266043321508616484806404794341814720802786452324232047814927400546308473330641915475211022963) (1798723614565160356339116587036894418615610839215572628331184805073883372554900011415512740699964132745815862538693189609051403272728399052800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-63510892715772376542170874002871400098717695465357769788929874205628478271640360448752140512003800224434601044515492586306898453832 : Int) * 35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 + (804661219297827572854713884593666283513036051746190296018656691131117888850753770541756931678746471978075322109169395085265605762630988027143 : Int) * 219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125) * (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 : Int) = (-798675681284555775931050380594581381256166475288754592992769873808454552368913673382155039128741839674326573673053741690483357871591423374464428353219813 : Int) * 219701695435985749629532550427460631278987000137207086549333691605489955964914189353192276945340957929512392099436222093825048828125 * 35881032103533588406972507502450257493423094143313241001515582605110192990186057370574384022274609193474976167005619990123415005544296375910400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) = N3.frac (-798675681284555775931050380594581381256166475288754592992769873808454552368913673382155039128741839674326573673053741690483357871591423374464428353219813) (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823483522404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-798675681284555775931050380594581381256166475288754592992769873808454552368913673382155039128741839674326573673053741690483357871591423374464428353219813 : Int) * 823483522404 + (1 : Int) * 2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000) * (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 : Int) = (-798675681281200712475856385017049340652243224687258543863530933543534269005228236600196686891521173993686523205937056900105376168726459007309228353219813 : Int) * 2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 * 823483522404 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) + ((q11EdgeS002G015082F02LogUp - q11EdgeS002G015082F02LogDown) / q11EdgeS002G015082F02LogDown)) = N3.frac (-798675681281200712475856385017049340652243224687258543863530933543534269005228236600196686891521173993686523205937056900105376168726459007309228353219813) (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5396170843695481069017349761110683255846832517646717884993554415221650117664700034246538222099892398237447587616079568827154209818185197158400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-798675681281200712475856385017049340652243224687258543863530933543534269005228236600196686891521173993686523205937056900105376168726459007309228353219813 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000) * (5396170843695481069017349761110683255846832517646717884993554415221650117664700034246538222099892398237447587616079568827154209818185197158400000000000000000000 : Int) = (17141789590634175030836681096747700965833089404681043306255350907484315730713473292751180654230433384097639111310714901093987622768617502277019048663055664523431 : Int) * 2762839471972086307336883077688669826993578249035119557116699860593484860244326417534227569715144907897573164859432739239502955426910820945100800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) + ((q11EdgeS002G015082F02LogUp - q11EdgeS002G015082F02LogDown) / q11EdgeS002G015082F02LogDown)) + ((q11EdgeS002G015082F02LogK : Rat) * L2.hi)) = N3.frac (17141789590634175030836681096747700965833089404681043306255350907484315730713473292751180654230433384097639111310714901093987622768617502277019048663055664523431) (5396170843695481069017349761110683255846832517646717884993554415221650117664700034246538222099892398237447587616079568827154209818185197158400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1798723614565160356339116587036894418615610839215572628331184805073883372554900011415512740699964132745815862538693189609051403272728399052800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492772471712 : Int) * 1798723614565160356339116587036894418615610839215572628331184805073883372554900011415512740699964132745815862538693189609051403272728399052800000000000000000000 ≤ (5713929863461865055043949923423049794361008790068845848027096046572266043321508616484806404794341814720802786452324232047814927400546308473330641915475211022963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1354731280014290148116732631750544438366733212126822973601996572366215334441746113216074297861923076382897488194591913616279579474659982349523876435146244620288 rfl
  have hInt115 : (5713929863461865055043949923423049794361008790068845848027096046572266043321508616484806404794341814720802786452324232047814927400546308473330641915475211022963 : Int) * 1099511627776 < ((3492772471712 : Int)+1) * 1798723614565160356339116587036894418615610839215572628331184805073883372554900011415512740699964132745815862538693189609051403272728399052800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443992334550870208222383955286349980248877627088749654729188232707668038113153898199438442838041056362918374344101275992771823798068416703276123564853755379711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) + ((q11EdgeS002G015082F02LogK : Rat) * L2.lo))) = N3.frac (3492772471712) 1099511627776 := root129_rdn_cert (3492772471712 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5396170843695481069017349761110683255846832517646717884993554415221650117664700034246538222099892398237447587616079568827154209818185197158400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492772471764 : Int)-1) * 5396170843695481069017349761110683255846832517646717884993554415221650117664700034246538222099892398237447587616079568827154209818185197158400000000000000000000 < (17141789590634175030836681096747700965833089404681043306255350907484315730713473292751180654230433384097639111310714901093987622768617502277019048663055664523431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175933585031905248414900778909756868581576577493139221393857278999770100321167148847786658983657009870449516006481937285435831886348834216090254254994102419455 rfl
  have hInt119 : (17141789590634175030836681096747700965833089404681043306255350907484315730713473292751180654230433384097639111310714901093987622768617502277019048663055664523431 : Int) * 1099511627776 ≤ (3492772471764 : Int) * 5396170843695481069017349761110683255846832517646717884993554415221650117664700034246538222099892398237447587616079568827154209818185197158400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3220237258663575820602448982200926387265255940153578663599697136221880017343532885398751563116235388366998071609597631541718377931836362942309745745005897580544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) + ((q11EdgeS002G015082F02LogUp - q11EdgeS002G015082F02LogDown) / q11EdgeS002G015082F02LogDown)) + ((q11EdgeS002G015082F02LogK : Rat) * L2.hi))) = N3.frac (3492772471764) 1099511627776 := root129_rup_cert (3492772471764 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082F02LogPositive.lo = N3.frac (109149139741) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G015082F02LogPositive.hi = N3.frac (873193117941) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492772471712 : Int) * 34359738368 = (109149139741 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) + ((q11EdgeS002G015082F02LogK : Rat) * L2.lo))) = q11EdgeS002G015082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492772471764 : Int) * 274877906944 = (873193117941 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082F02LogY * q11EdgeS002G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F02LogY) * q11EdgeS002G015082F02LogP6) / ((1 : Rat) - (q11EdgeS002G015082F02LogY ^ 2))))) + ((q11EdgeS002G015082F02LogUp - q11EdgeS002G015082F02LogDown) / q11EdgeS002G015082F02LogDown)) + ((q11EdgeS002G015082F02LogK : Rat) * L2.hi))) = q11EdgeS002G015082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082F02LogValue : QI := ⟨((109149139741 : Rat) / 34359738368), ((873193117941 : Rat) / 274877906944)⟩
theorem q11EdgeS002G015082F02LogValue_exact : logI q11EdgeS002G015082F02LogArgument = q11EdgeS002G015082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082F02LogArgument q11EdgeS002G015082F02LogK q11EdgeS002G015082F02LogPositive q11EdgeS002G015082F02LogValue q11EdgeS002G015082F02LogK_exact q11EdgeS002G015082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F02LogArgument = N3.frac (605632828070386645768005891315674369435496041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (605632828070386645768005891315674369435496041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605632828070386645768005891315674369435496040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F02LogPositive.lo = N3.frac (109149139741) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G015082F02LogPositive.hi = N3.frac (873193117941) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G015082F02LogValue.lo = N3.frac (109149139741) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G015082F02LogValue.hi = N3.frac (873193117941) (274877906944) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109149139741 : Int) * 34359738368 = (109149139741 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G015082F02LogPositive.lo = q11EdgeS002G015082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873193117941 : Int) * 274877906944 = (873193117941 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G015082F02LogPositive.hi = q11EdgeS002G015082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082F02AtanMagnitude : Rat := ((24595261988132231864429 : Rat) / 840187958450000000000)
def q11EdgeS002G015082F02AtanReduced : Rat := ((840187958450000000000 : Rat) / 24595261988132231864429)
def q11EdgeS002G015082F02AtanRatio : Rat := ((840187958450000000000 : Rat) / 24595261988132231864429)
def q11EdgeS002G015082F02AtanDown : Rat := ((18779967261 : Rat) / 549755813888)
def q11EdgeS002G015082F02AtanUp : Rat := ((37559934523 : Rat) / 1099511627776)
def q11EdgeS002G015082F02AtanIndex : Nat := 0
theorem q11EdgeS002G015082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082F02AtanArgument = q11EdgeS002G015082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082F02AtanArgument = N3.frac (24595261988132231864429) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (24595261988132231864429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24595261988132231864429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082F02AtanMagnitude = N3.frac (24595261988132231864429) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24595261988132231864429 : Int) * 840187958450000000000 = (24595261988132231864429 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082F02AtanArgument = q11EdgeS002G015082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082F02AtanMagnitude = q11EdgeS002G015082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G015082F02AtanMagnitude = N3.frac (24595261988132231864429) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (24595261988132231864429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23755074029682231864428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (24595261988132231864429 : Int) = (840187958450000000000 : Int) * 1 * (24595261988132231864429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082F02AtanMagnitude) = N3.frac (840187958450000000000) (24595261988132231864429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082F02AtanReduced = N3.frac (840187958450000000000) (24595261988132231864429) := rfl
  have hInt14 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 24595261988132231864429 = (840187958450000000000 : Int) * 24595261988132231864429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082F02AtanMagnitude) = q11EdgeS002G015082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082F02AtanIndex_exact : atIdx q11EdgeS002G015082F02AtanReduced = q11EdgeS002G015082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G015082F02AtanReduced = N3.frac (840187958450000000000) (24595261988132231864429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24595261988132231864429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24595261988132231864428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 24595261988132231864429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17873758320532231864428 rfl
  have hBridge13 : q11EdgeS002G015082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082F02AtanIndex]
theorem q11EdgeS002G015082F02AtanRatio_exact : (q11EdgeS002G015082F02AtanReduced - (q11EdgeS002G015082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082F02AtanReduced * ((q11EdgeS002G015082F02AtanIndex : Rat) / 4)) = q11EdgeS002G015082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G015082F02AtanReduced = N3.frac (840187958450000000000) (24595261988132231864429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 24595261988132231864429) * (24595261988132231864429 : Int) = (840187958450000000000 : Int) * 24595261988132231864429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082F02AtanReduced - ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (24595261988132231864429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24595261988132231864429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082F02AtanReduced * ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082F02AtanReduced * ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (24595261988132231864429 : Int) = (840187958450000000000 : Int) * 24595261988132231864429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F02AtanReduced - ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F02AtanReduced * ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (24595261988132231864429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082F02AtanRatio = N3.frac (840187958450000000000) (24595261988132231864429) := rfl
  have hInt35 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24595261988132231864429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 24595261988132231864429 = (840187958450000000000 : Int) * 24595261988132231864429 := rfl
  have hBridge38 : ((q11EdgeS002G015082F02AtanReduced - ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F02AtanReduced * ((q11EdgeS002G015082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082F02AtanDown_exact : rdn q11EdgeS002G015082F02AtanRatio = q11EdgeS002G015082F02AtanDown := by
  have hBridge1 : q11EdgeS002G015082F02AtanRatio = N3.frac (840187958450000000000) (24595261988132231864429) := rfl
  have hInt2 : 0 < (24595261988132231864429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37559934522 : Int) * 24595261988132231864429 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7471584001524779082062 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((37559934522 : Int)+1) * 24595261988132231864429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17123677986607452782366 rfl
  have hBridge5 : (rdn q11EdgeS002G015082F02AtanRatio) = N3.frac (37559934522) 1099511627776 := root129_rdn_cert (37559934522 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37559934522 : Int) * 549755813888 = (18779967261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082F02AtanRatio) = q11EdgeS002G015082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082F02AtanUp_exact : rup q11EdgeS002G015082F02AtanRatio = q11EdgeS002G015082F02AtanUp := by
  have hBridge1 : q11EdgeS002G015082F02AtanRatio = N3.frac (840187958450000000000) (24595261988132231864429) := rfl
  have hInt2 : 0 < (24595261988132231864429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37559934523 : Int)-1) * 24595261988132231864429 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7471584001524779082061 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (37559934523 : Int) * 24595261988132231864429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17123677986607452782367 rfl
  have hBridge5 : (rup q11EdgeS002G015082F02AtanRatio) = N3.frac (37559934523) 1099511627776 := root129_rup_cert (37559934523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F02AtanUp = N3.frac (37559934523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37559934523 : Int) * 1099511627776 = (37559934523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082F02AtanRatio) = q11EdgeS002G015082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082F02AtanH0 : Rat := ((88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623 : Rat) / (35 * 2 ^ 390))
def q11EdgeS002G015082F02AtanH1 : Rat := ((291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931 : Rat) / (105 * 2 ^ 312))
def q11EdgeS002G015082F02AtanH2 : Rat := ((193087964745559173914649392921884110569045668146756892139472828438457183 : Rat) / (35 * 2 ^ 234))
def q11EdgeS002G015082F02AtanH3 : Rat := ((91261025700857494271519131012215633259051642501 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G015082F02AtanH4 : Rat := ((301942892673392013078445 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G015082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F02AtanP1 : Rat := ((352687170324231842121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G015082F02AtanP2 : Rat := ((124388240111313721748210862585177069778641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G015082F02AtanP3 : Rat := ((43870136426470349735024451784191813201055778339267729129937561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G015082F02AtanP4 : Rat := ((15472434277989835884610089341142163570015660216009076012176466591800477972739806881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G015082F02AtanP5 : Rat := ((5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G015082F02AtanP6 : Rat := ((1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G015082F02AtanH6_exact : hsum (-q11EdgeS002G015082F02AtanDown ^ 2) 6 0 = q11EdgeS002G015082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge8 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (-352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082F02AtanH5_exact : hsum (-q11EdgeS002G015082F02AtanDown ^ 2) 5 1 = q11EdgeS002G015082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge8 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (-352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-352687170324231842121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH6)) = q11EdgeS002G015082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F02AtanDown ^ 2) 5 0 q11EdgeS002G015082F02AtanH6 q11EdgeS002G015082F02AtanH5 q11EdgeS002G015082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0664876f8d6f69b7 : q11EdgeS002G015082F02AtanH4 = N3.frac (301942892673392013078445) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanH4_exact : hsum (-q11EdgeS002G015082F02AtanDown ^ 2) 4 2 = q11EdgeS002G015082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge8 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (-352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F02AtanH4 = N3.frac (301942892673392013078445) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0664876f8d6f69b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-352687170324231842121 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-32062470029475622011 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH5) = N3.frac (-32062470029475622011) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-32062470029475622011 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301942892673392013078445 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH5)) = N3.frac (301942892673392013078445) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301942892673392013078445 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301942892673392013078445 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH5)) = q11EdgeS002G015082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F02AtanDown ^ 2) 4 1 q11EdgeS002G015082F02AtanH5 q11EdgeS002G015082F02AtanH4 q11EdgeS002G015082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0184d46fe4ffa0f : q11EdgeS002G015082F02AtanH3 = N3.frac (91261025700857494271519131012215633259051642501) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanH3_exact : hsum (-q11EdgeS002G015082F02AtanDown ^ 2) 3 3 = q11EdgeS002G015082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge8 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (-352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F02AtanH3 = N3.frac (91261025700857494271519131012215633259051642501) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0184d46fe4ffa0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F02AtanH4 = N3.frac (301942892673392013078445) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0664876f8d6f69b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-352687170324231842121 : Int) * (301942892673392013078445 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-11832376046276873744453004650293638492020205 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH4) = N3.frac (-11832376046276873744453004650293638492020205) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-11832376046276873744453004650293638492020205 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91261025700857494271519131012215633259051642501 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH4)) = N3.frac (91261025700857494271519131012215633259051642501) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91261025700857494271519131012215633259051642501 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91261025700857494271519131012215633259051642501 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH4)) = q11EdgeS002G015082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F02AtanDown ^ 2) 3 2 q11EdgeS002G015082F02AtanH4 q11EdgeS002G015082F02AtanH3 q11EdgeS002G015082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e95c733904c9eda : q11EdgeS002G015082F02AtanH2 = N3.frac (193087964745559173914649392921884110569045668146756892139472828438457183) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanH2_exact : hsum (-q11EdgeS002G015082F02AtanDown ^ 2) 2 4 = q11EdgeS002G015082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge8 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (-352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F02AtanH2 = N3.frac (193087964745559173914649392921884110569045668146756892139472828438457183) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e95c733904c9eda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F02AtanH3 = N3.frac (91261025700857494271519131012215633259051642501) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0184d46fe4ffa0f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-352687170324231842121 : Int) * (91261025700857494271519131012215633259051642501 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-32186592915322426704754244374520419917076614802786281015569965584621 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH3) = N3.frac (-32186592915322426704754244374520419917076614802786281015569965584621) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-32186592915322426704754244374520419917076614802786281015569965584621 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193087964745559173914649392921884110569045668146756892139472828438457183 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH3)) = N3.frac (193087964745559173914649392921884110569045668146756892139472828438457183) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193087964745559173914649392921884110569045668146756892139472828438457183 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193087964745559173914649392921884110569045668146756892139472828438457183 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH3)) = q11EdgeS002G015082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F02AtanDown ^ 2) 2 3 q11EdgeS002G015082F02AtanH3 q11EdgeS002G015082F02AtanH2 q11EdgeS002G015082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a110b49a99aee446 : q11EdgeS002G015082F02AtanH1 = N3.frac (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanH1_exact : hsum (-q11EdgeS002G015082F02AtanDown ^ 2) 1 5 = q11EdgeS002G015082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge8 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (-352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F02AtanH1 = N3.frac (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a110b49a99aee446
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F02AtanH2 = N3.frac (193087964745559173914649392921884110569045668146756892139472828438457183) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e95c733904c9eda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-352687170324231842121 : Int) * (193087964745559173914649392921884110569045668146756892139472828438457183 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-68099647909776301616342871944395121519480630123320155510864156464189163060869278323274405143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH2) = N3.frac (-68099647909776301616342871944395121519480630123320155510864156464189163060869278323274405143) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-68099647909776301616342871944395121519480630123320155510864156464189163060869278323274405143 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH2)) = N3.frac (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH2)) = q11EdgeS002G015082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F02AtanDown ^ 2) 1 4 q11EdgeS002G015082F02AtanH2 q11EdgeS002G015082F02AtanH1 q11EdgeS002G015082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43afd20ce90de8a2 : q11EdgeS002G015082F02AtanH0 = N3.frac (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanH0_exact : hsum (-q11EdgeS002G015082F02AtanDown ^ 2) 0 6 = q11EdgeS002G015082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge8 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (-352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F02AtanH0 = N3.frac (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43afd20ce90de8a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F02AtanH1 = N3.frac (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a110b49a99aee446
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-352687170324231842121 : Int) * (291825178623582596422595345274535267803780067025578660424664502350051535644889342363482024607931 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-34307665492704952145317110956914303351009969831287776152136713276258172400368363367588317259517854914590040305487217 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH1) = N3.frac (-34307665492704952145317110956914303351009969831287776152136713276258172400368363367588317259517854914590040305487217) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-34307665492704952145317110956914303351009969831287776152136713276258172400368363367588317259517854914590040305487217 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH1)) = N3.frac (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F02AtanDown ^ 2)) * q11EdgeS002G015082F02AtanH1)) = q11EdgeS002G015082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F02AtanDown ^ 2) 0 5 q11EdgeS002G015082F02AtanH1 q11EdgeS002G015082F02AtanH0 q11EdgeS002G015082F02AtanH1_exact hBridge33
theorem q11EdgeS002G015082F02AtanP0_exact : (q11EdgeS002G015082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08318e9b2cf33077 : q11EdgeS002G015082F02AtanP1 = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanP1_exact : (q11EdgeS002G015082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G015082F02AtanP1 = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_08318e9b2cf33077
  have hBridge2 : q11EdgeS002G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge10 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (352687170324231842121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02AtanP0 * (q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352687170324231842121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (352687170324231842121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F02AtanP0 * (q11EdgeS002G015082F02AtanDown ^ 2)) = q11EdgeS002G015082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02AtanDown ^ 2) 0 q11EdgeS002G015082F02AtanP0 q11EdgeS002G015082F02AtanP1 q11EdgeS002G015082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5126b09c4437b60 : q11EdgeS002G015082F02AtanP2 = N3.frac (124388240111313721748210862585177069778641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanP2_exact : (q11EdgeS002G015082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G015082F02AtanP2 = N3.frac (124388240111313721748210862585177069778641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f5126b09c4437b60
  have hBridge2 : q11EdgeS002G015082F02AtanP1 = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_08318e9b2cf33077
  have hBridge3 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge10 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (352687170324231842121 : Int) * (352687170324231842121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (124388240111313721748210862585177069778641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02AtanP1 * (q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (124388240111313721748210862585177069778641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124388240111313721748210862585177069778641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (124388240111313721748210862585177069778641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F02AtanP1 * (q11EdgeS002G015082F02AtanDown ^ 2)) = q11EdgeS002G015082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02AtanDown ^ 2) 1 q11EdgeS002G015082F02AtanP1 q11EdgeS002G015082F02AtanP2 q11EdgeS002G015082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_201b96351b104345 : q11EdgeS002G015082F02AtanP3 = N3.frac (43870136426470349735024451784191813201055778339267729129937561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanP3_exact : (q11EdgeS002G015082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G015082F02AtanP3 = N3.frac (43870136426470349735024451784191813201055778339267729129937561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_201b96351b104345
  have hBridge2 : q11EdgeS002G015082F02AtanP2 = N3.frac (124388240111313721748210862585177069778641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f5126b09c4437b60
  have hBridge3 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge10 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124388240111313721748210862585177069778641 : Int) * (352687170324231842121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (43870136426470349735024451784191813201055778339267729129937561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02AtanP2 * (q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (43870136426470349735024451784191813201055778339267729129937561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43870136426470349735024451784191813201055778339267729129937561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (43870136426470349735024451784191813201055778339267729129937561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F02AtanP2 * (q11EdgeS002G015082F02AtanDown ^ 2)) = q11EdgeS002G015082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02AtanDown ^ 2) 2 q11EdgeS002G015082F02AtanP2 q11EdgeS002G015082F02AtanP3 q11EdgeS002G015082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb4c1ca4b5ffd188 : q11EdgeS002G015082F02AtanP4 = N3.frac (15472434277989835884610089341142163570015660216009076012176466591800477972739806881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanP4_exact : (q11EdgeS002G015082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G015082F02AtanP4 = N3.frac (15472434277989835884610089341142163570015660216009076012176466591800477972739806881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb4c1ca4b5ffd188
  have hBridge2 : q11EdgeS002G015082F02AtanP3 = N3.frac (43870136426470349735024451784191813201055778339267729129937561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_201b96351b104345
  have hBridge3 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge10 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43870136426470349735024451784191813201055778339267729129937561 : Int) * (352687170324231842121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15472434277989835884610089341142163570015660216009076012176466591800477972739806881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02AtanP3 * (q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (15472434277989835884610089341142163570015660216009076012176466591800477972739806881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15472434277989835884610089341142163570015660216009076012176466591800477972739806881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15472434277989835884610089341142163570015660216009076012176466591800477972739806881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F02AtanP3 * (q11EdgeS002G015082F02AtanDown ^ 2)) = q11EdgeS002G015082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02AtanDown ^ 2) 3 q11EdgeS002G015082F02AtanP3 q11EdgeS002G015082F02AtanP4 q11EdgeS002G015082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14500edee8519103 : q11EdgeS002G015082F02AtanP5 = N3.frac (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanP5_exact : (q11EdgeS002G015082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G015082F02AtanP5 = N3.frac (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_14500edee8519103
  have hBridge2 : q11EdgeS002G015082F02AtanP4 = N3.frac (15472434277989835884610089341142163570015660216009076012176466591800477972739806881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb4c1ca4b5ffd188
  have hBridge3 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge10 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15472434277989835884610089341142163570015660216009076012176466591800477972739806881 : Int) * (352687170324231842121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02AtanP4 * (q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F02AtanP4 * (q11EdgeS002G015082F02AtanDown ^ 2)) = q11EdgeS002G015082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02AtanDown ^ 2) 4 q11EdgeS002G015082F02AtanP4 q11EdgeS002G015082F02AtanP5 q11EdgeS002G015082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_50859f5c8adffbd2 : q11EdgeS002G015082F02AtanP6 = N3.frac (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanP6_exact : (q11EdgeS002G015082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G015082F02AtanP6 = N3.frac (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_50859f5c8adffbd2
  have hBridge2 : q11EdgeS002G015082F02AtanP5 = N3.frac (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_14500edee8519103
  have hBridge3 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18779967261 : Int) * (18779967261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352687170324231842121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F02AtanDown ^ 2) = (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanDown) := pow_two q11EdgeS002G015082F02AtanDown
  have hBridge10 : (q11EdgeS002G015082F02AtanDown ^ 2) = N3.frac (352687170324231842121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5456929063531884374956328056956193098086830945715504985704039033144744170437223162396127976452421434601 : Int) * (352687170324231842121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F02AtanP5 * (q11EdgeS002G015082F02AtanDown ^ 2)) = N3.frac (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F02AtanP5 * (q11EdgeS002G015082F02AtanDown ^ 2)) = q11EdgeS002G015082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F02AtanDown ^ 2) 5 q11EdgeS002G015082F02AtanP5 q11EdgeS002G015082F02AtanP6 q11EdgeS002G015082F02AtanP5_exact hBridge19
def q11EdgeS002G015082F02AtanSeries : QI := ⟨((6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Rat) / (455 * 2 ^ 507)), ((6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G015082F02AtanShifted : QI := ⟨((6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Rat) / (455 * 2 ^ 507)), ((6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G015082F02AtanPositive : QI := ⟨((5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429 : Rat) / (8678436279296875 * 2 ^ 507)), ((5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS002G015082F02AtanValue : QI := ⟨((1689563491547 : Rat) / 1099511627776), ((1689563491549 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7bcd4621f16219ac : q11EdgeS002G015082F02AtanSeries.lo = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22cf02fe7131d9a9 : q11EdgeS002G015082F02AtanSeries.hi = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanSeries_exact : atser q11EdgeS002G015082F02AtanRatio = q11EdgeS002G015082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082F02AtanRatio q11EdgeS002G015082F02AtanDown q11EdgeS002G015082F02AtanUp q11EdgeS002G015082F02AtanH0 q11EdgeS002G015082F02AtanP6 q11EdgeS002G015082F02AtanSeries
    q11EdgeS002G015082F02AtanDown_exact q11EdgeS002G015082F02AtanUp_exact q11EdgeS002G015082F02AtanH0_exact q11EdgeS002G015082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F02AtanDown = N3.frac (18779967261) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082F02AtanUp = N3.frac (37559934523) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082F02AtanH0 = N3.frac (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43afd20ce90de8a2
  have hBridge7 : q11EdgeS002G015082F02AtanP6 = N3.frac (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_50859f5c8adffbd2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18779967261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18779967261 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (18779967261 : Int) * (88226186214430928483359732713364780620027605996011312760052040512234158595753383406200368093682693180492256657981780623 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (1656884888669902362663328163642701277194565721521299750219408869476003168394130273998423577205509958851952543900907114434424183603 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanH0) = N3.frac (1656884888669902362663328163642701277194565721521299750219408869476003168394130273998423577205509958851952543900907114434424183603) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18779967261 : Int) * (1924588870077120667563132529309945482570679916904904316869294718075936367672110077814077650904496865539599481421707758628721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36143715970933308681982093551044899084372214957984303521142924821626309896801486044136540728898238172510797360152249441757070634303181 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanP6) = N3.frac (36143715970933308681982093551044899084372214957984303521142924821626309896801486044136540728898238172510797360152249441757070634303181) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36143715970933308681982093551044899084372214957984303521142924821626309896801486044136540728898238172510797360152249441757070634303181 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36143715970933308681982093551044899084372214957984303521142924821626309896801486044136540728898238172510797360152249441757070634303181 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanP6) / (13 : Rat)) = N3.frac (36143715970933308681982093551044899084372214957984303521142924821626309896801486044136540728898238172510797360152249441757070634303181) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((1656884888669902362663328163642701277194565721521299750219408869476003168394130273998423577205509958851952543900907114434424183603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36143715970933308681982093551044899084372214957984303521142924821626309896801486044136540728898238172510797360152249441757070634303181 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanH0) - ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanP6) / (13 : Rat))) = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((1656884888669902362663328163642701277194565721521299750219408869476003168394130273998423577205509958851952543900907114434424183603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36143715970933308681982093551044899084372214957984303521142924821626309896801486044136540728898238172510797360152249441757070634303181 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6509915496637654811217155149488343565351992458677841801460509418013217259663841635260494319829613629103416661908725785963269166982525890119983012357215751 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanH0) + ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanP6) / (13 : Rat))) = N3.frac (6509915496637654811217155149488343565351992458677841801460509418013217259663841635260494319829613629103416661908725785963269166982525890119983012357215751) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37559934523 : Int) * 549755813888 - (18779967261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G015082F02AtanUp - q11EdgeS002G015082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((6509915496637654811217155149488343565351992458677841801460509418013217259663841635260494319829613629103416661908725785963269166982525890119983012357215751 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanH0) + ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F02AtanUp - q11EdgeS002G015082F02AtanDown)) = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082F02AtanSeries.lo = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bcd4621f16219ac
  have hBridge52 : q11EdgeS002G015082F02AtanSeries.hi = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22cf02fe7131d9a9
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanH0) - ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanP6) / (13 : Rat))) = q11EdgeS002G015082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanH0) + ((q11EdgeS002G015082F02AtanDown * q11EdgeS002G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F02AtanUp - q11EdgeS002G015082F02AtanDown)) = q11EdgeS002G015082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c88a7d90196c1456 : q11EdgeS002G015082F02AtanShifted.lo = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bc39d8055293162 : q11EdgeS002G015082F02AtanShifted.hi = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanShifted_exact : atanS q11EdgeS002G015082F02AtanReduced = q11EdgeS002G015082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082F02AtanReduced q11EdgeS002G015082F02AtanRatio q11EdgeS002G015082F02AtanIndex q11EdgeS002G015082F02AtanSeries q11EdgeS002G015082F02AtanShifted
    q11EdgeS002G015082F02AtanIndex_exact q11EdgeS002G015082F02AtanRatio_exact q11EdgeS002G015082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F02AtanSeries.lo = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bcd4621f16219ac
  have hBridge5 : q11EdgeS002G015082F02AtanSeries.hi = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22cf02fe7131d9a9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082F02AtanSeries.lo) = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082F02AtanSeries.hi) = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082F02AtanShifted.lo = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c88a7d90196c1456
  have hBridge17 : q11EdgeS002G015082F02AtanShifted.hi = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bc39d8055293162
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082F02AtanSeries.lo) = q11EdgeS002G015082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082F02AtanSeries.hi) = q11EdgeS002G015082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_87e2dd0634355be6 : q11EdgeS002G015082F02AtanPositive.lo = N3.frac (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2337837fa101ae9 : q11EdgeS002G015082F02AtanPositive.hi = N3.frac (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F02AtanPositive_exact : atanP q11EdgeS002G015082F02AtanMagnitude = q11EdgeS002G015082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082F02AtanMagnitude q11EdgeS002G015082F02AtanReduced q11EdgeS002G015082F02AtanShifted q11EdgeS002G015082F02AtanPositive
    q11EdgeS002G015082F02AtanReduced_exact q11EdgeS002G015082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F02AtanMagnitude = N3.frac (24595261988132231864429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (24595261988132231864429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23755074029682231864428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082F02AtanShifted.lo = N3.frac (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c88a7d90196c1456
  have hBridge24 : q11EdgeS002G015082F02AtanShifted.hi = N3.frac (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bc39d8055293162
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (6509915496811042944810145440660050931020436143872618675839484256104149439428190285304805032372916763489877702787353868685466434245395620214474732305257991 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F02AtanShifted.hi) = N3.frac (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (6509915496637654808687095031523011957613245910104698865554454370954316013183836897746652627053509606013858810885849113887513351771868429196988067955993081 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F02AtanShifted.lo) = N3.frac (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082F02AtanPositive.lo = N3.frac (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87e2dd0634355be6
  have hBridge46 : q11EdgeS002G015082F02AtanPositive.hi = N3.frac (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2337837fa101ae9
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F02AtanShifted.hi) = q11EdgeS002G015082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F02AtanShifted.lo) = q11EdgeS002G015082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082F02AtanValue_exact : atanI q11EdgeS002G015082F02AtanArgument = q11EdgeS002G015082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082F02AtanArgument q11EdgeS002G015082F02AtanMagnitude q11EdgeS002G015082F02AtanPositive q11EdgeS002G015082F02AtanValue
    q11EdgeS002G015082F02AtanMagnitude_exact q11EdgeS002G015082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F02AtanArgument = N3.frac (24595261988132231864429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (24595261988132231864429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24595261988132231864429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F02AtanPositive.lo = N3.frac (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87e2dd0634355be6
  have hBridge10 : q11EdgeS002G015082F02AtanPositive.hi = N3.frac (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2337837fa101ae9
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1689563491547 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2604985137770042603926902615726395259429893491321181303392170072949754354041960622713200784646334308170210926385481347063532386140932807280294278330710159012133972475904 rfl
  have hInt13 : (5587582786299029806662895789299081548574939077278961171080512699317284625053989001398152036349159211884594627284291571385014123396086050422718516192659048098681805785429 : Int) * 1099511627776 < ((1689563491547 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1031227573638025147186381837536684853506073625254977093128575953621878647335302371602931764202021139836755482984733087285085415930302187444472518674089840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS002G015082F02AtanPositive.lo) = N3.frac (1689563491547) 1099511627776 := root129_rdn_cert (1689563491547 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1689563491549 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2604985210819539755339549224078968404687549083222328437906164093686780900056543709655096250730352245659645176449522799642131799640838972744598393471325729395861018902527 rfl
  have hInt17 : (5587582786302336922924878931277467387769332827917620012850885396173927803859185531434081650737290322798024405245770911849802394058231144029579072403280438183084448364203 : Int) * 1099511627776 ≤ (1689563491549 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1031227500588527995773735229184111708248418033353829958614581932884852101320719284661036298118003202347321232920691634706486002430396021980168403533474270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS002G015082F02AtanPositive.hi) = N3.frac (1689563491549) 1099511627776 := root129_rup_cert (1689563491549 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082F02AtanValue.lo = N3.frac (1689563491547) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082F02AtanValue.hi = N3.frac (1689563491549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689563491547 : Int) * 1099511627776 = (1689563491547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082F02AtanPositive.lo) = q11EdgeS002G015082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689563491549 : Int) * 1099511627776 = (1689563491549 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082F02AtanPositive.hi) = q11EdgeS002G015082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082F02 : EV := ⟨⟨((1723679059787 : Rat) / 549755813888), ((3447358119703 : Rat) / 1099511627776)⟩, ⟨((109149139741 : Rat) / 68719476736), ((873193117941 : Rat) / 549755813888)⟩, ⟨((1689563491547 : Rat) / 1099511627776), ((1689563491549 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082F02AtU_exact : edge q11EdgeS002G015082F02U q11EdgeS002G015082Y = q11EdgeS002G015082F02 := by
  refine q11Edge082_exact q11EdgeS002G015082F02U q11EdgeS002G015082Y q11EdgeS002G015082F02LogArgument q11EdgeS002G015082F02AtanArgument q11EdgeS002G015082F02LogValue q11EdgeS002G015082F02AtanValue q11EdgeS002G015082F02
    q11EdgeS002G015082F02LogArgument_exact q11EdgeS002G015082F02AtanArgument_exact q11EdgeS002G015082F02LogValue_exact q11EdgeS002G015082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F02U = N3.frac (24595261988132231864429) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (24595261988132231864429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24595261988132231864429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082F02LogValue.lo = N3.frac (109149139741) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G015082F02LogValue.hi = N3.frac (873193117941) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (109149139741 : Int) * (68719476736 : Int) = (109149139741 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.lo) = N3.frac (109149139741) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873193117941 : Int) * (549755813888 : Int) = (873193117941 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.hi) = N3.frac (873193117941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082F02AtanValue.lo = N3.frac (1689563491547) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082F02AtanValue.hi = N3.frac (1689563491549) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((109149139741 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (40429663005 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.lo) - (1 : Rat)) = N3.frac (40429663005) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69089493820154057000543584256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24595261988132231864429 : Int) * (40429663005 : Int) * (69089493820154057000543584256000 : Int) = (198875630739974488731477463349829 : Int) * 5026922286208286605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.lo) - (1 : Rat))) = N3.frac (198875630739974488731477463349829) (69089493820154057000543584256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1689563491547 : Int) * (8636186727519257125067948032 : Int) = (2218048282241449628472109375 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.lo) = N3.frac (2218048282241449628472109375) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69089493820154057000543584256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69089493820154057000543584256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((198875630739974488731477463349829 : Int) * 8636186727519257125067948032 + (2218048282241449628472109375 : Int) * 69089493820154057000543584256000) * (69089493820154057000543584256000 : Int) = (216620016997906085759254338349829 : Int) * 69089493820154057000543584256000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.lo)) = N3.frac (216620016997906085759254338349829) (69089493820154057000543584256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873193117941 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323437304053 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.hi) - (1 : Rat)) = N3.frac (323437304053) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24595261988132231864429 : Int) * (323437304053 : Int) * (2763579752806162280021743370240000 : Int) = (7955025229918717955104817548230737 : Int) * 5026922286208286605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.hi) - (1 : Rat))) = N3.frac (7955025229918717955104817548230737) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1689563491549 : Int) * (8636186727519257125067948032 : Int) = (2218048282244075215842265625 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.hi) = N3.frac (2218048282244075215842265625) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7955025229918717955104817548230737 : Int) * 8636186727519257125067948032 + (2218048282244075215842265625 : Int) * 2763579752806162280021743370240000) * (2763579752806162280021743370240000 : Int) = (8664800680236822024174342548230737 : Int) * 2763579752806162280021743370240000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.hi)) = N3.frac (8664800680236822024174342548230737) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69089493820154057000543584256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3447358119574 : Int) * 69089493820154057000543584256000 ≤ (216620016997906085759254338349829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66725452353249098416153694306304 rfl
  have hInt80 : (216620016997906085759254338349829 : Int) * 1099511627776 < ((3447358119574 : Int)+1) * 69089493820154057000543584256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2364041466904958584389889949695 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.lo))) = N3.frac (3447358119574) 1099511627776 := root129_rdn_cert (3447358119574 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2763579752806162280021743370240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3447358119703 : Int)-1) * 2763579752806162280021743370240000 < (8664800680236822024174342548230737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1410701238704173113242603237670911 rfl
  have hInt84 : (8664800680236822024174342548230737 : Int) * 1099511627776 ≤ (3447358119703 : Int) * 2763579752806162280021743370240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352878514101989166779140132569088 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.hi))) = N3.frac (3447358119703) 1099511627776 := root129_rup_cert (3447358119703 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082F02.g.lo = N3.frac (1723679059787) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3447358119574 : Int) * 549755813888 = (1723679059787 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.lo))) = q11EdgeS002G015082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082F02.g.hi = N3.frac (3447358119703) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3447358119703 : Int) * 1099511627776 = (3447358119703 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F02AtanValue.hi))) = q11EdgeS002G015082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082F02.l.lo = N3.frac (109149139741) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (109149139741 : Int) * 68719476736 = (109149139741 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.lo) = q11EdgeS002G015082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082F02.l.hi = N3.frac (873193117941) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873193117941 : Int) * 549755813888 = (873193117941 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F02LogValue.hi) = q11EdgeS002G015082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082F02.a.lo = N3.frac (1689563491547) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689563491547 : Int) * 1099511627776 = (1689563491547 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082F02AtanValue.lo = q11EdgeS002G015082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082F02.a.hi = N3.frac (1689563491549) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689563491549 : Int) * 1099511627776 = (1689563491549 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082F02AtanValue.hi = q11EdgeS002G015082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082F02_exact : edge (q11EdgeS002G015082X + frequencyEdge 2) q11EdgeS002G015082Y = q11EdgeS002G015082F02 := by
  rw [q11EdgeS002G015082F02U_exact]
  exact q11EdgeS002G015082F02AtU_exact

end Li2Lean.P0.Q11Data
end
