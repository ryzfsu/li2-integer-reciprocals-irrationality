/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082P06U : Rat := ((6364854925691067512049 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082P06LogArgument : Rat := ((55719931016710401922225223288859594760178401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082P06AtanArgument : Rat := ((6364854925691067512049 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082P06U_exact : q11EdgeS004G013082X - pinnedEdge 6 = q11EdgeS004G013082P06U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (32 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (6364854925691067512049 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 6) = N3.frac (6364854925691067512049) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P06U = N3.frac (6364854925691067512049) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6364854925691067512049 : Int) * 5580025277611661005000 = (6364854925691067512049 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 6) = q11EdgeS004G013082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P06LogArgument_exact : q11EdgeS004G013082P06U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P06LogArgument := by
  have hBridge1 : q11EdgeS004G013082P06U = N3.frac (6364854925691067512049) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364854925691067512049 : Int) * (6364854925691067512049 : Int) * (31136682098785094467084575955037610025000000 : Int) = (40511378225093844540622723288859594760178401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082P06U * q11EdgeS004G013082P06U) = N3.frac (40511378225093844540622723288859594760178401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06U ^ 2) = (q11EdgeS004G013082P06U * q11EdgeS004G013082P06U) := pow_two q11EdgeS004G013082P06U
  have hBridge8 : (q11EdgeS004G013082P06U ^ 2) = N3.frac (40511378225093844540622723288859594760178401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40511378225093844540622723288859594760178401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (55719931016710401922225223288859594760178401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P06U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (55719931016710401922225223288859594760178401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P06LogArgument = N3.frac (55719931016710401922225223288859594760178401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55719931016710401922225223288859594760178401 : Int) * 31136682098785094467084575955037610025000000 = (55719931016710401922225223288859594760178401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082P06U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P06AtanArgument_exact : q11EdgeS004G013082P06U / q11EdgeS004G013082Y = q11EdgeS004G013082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P06U = N3.frac (6364854925691067512049) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6364854925691067512049 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (6364854925691067512049 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P06U / q11EdgeS004G013082Y) = N3.frac (6364854925691067512049) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P06AtanArgument = N3.frac (6364854925691067512049) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6364854925691067512049 : Int) * 3899814456050000000000 = (6364854925691067512049 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P06U / q11EdgeS004G013082Y) = q11EdgeS004G013082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P06LogK : Int := 1
def q11EdgeS004G013082P06LogDown : Rat := ((983802831935 : Rat) / 1099511627776)
def q11EdgeS004G013082P06LogUp : Rat := ((15371919249 : Rat) / 17179869184)
def q11EdgeS004G013082P06LogY : Rat := ((-115708795841 : Rat) / 2083314459711)
theorem q11EdgeS004G013082P06LogK_exact : logRed q11EdgeS004G013082P06LogArgument = q11EdgeS004G013082P06LogK := by
  have hBridge1 : q11EdgeS004G013082P06LogArgument = N3.frac (55719931016710401922225223288859594760178401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15156746751045950543539396660312406562381601 : Int) * 55719931016710401922225223288859594760178401 + (-27123406428682465454484212584010456138874648 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P06LogArgument.num = (55719931016710401922225223288859594760178401 : Int) ∧ q11EdgeS004G013082P06LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (15156746751045950543539396660312406562381601) (-27123406428682465454484212584010456138874648) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55719931016710401922225223288859594760178401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55719931016710401922225223288859594760178401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55719931016710401922225223288859594760178401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62273364197570188934169151910075220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55719931016710401922225223288859594760178401 : Int) * 1 * (62273364197570188934169151910075220050000000 : Int) = (55719931016710401922225223288859594760178401 : Int) * 31136682098785094467084575955037610025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P06LogArgument / pow2z (1 : Int)) = N3.frac (55719931016710401922225223288859594760178401) (62273364197570188934169151910075220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (62273364197570188934169151910075220050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62273364197570188934169151910075220049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55719931016710401922225223288859594760178401 : Int) * 3 ≤ (4 : Int) * 62273364197570188934169151910075220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81933663740149549970000937773722095919464797 rfl
  have hBridge42 : (q11EdgeS004G013082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (62273364197570188934169151910075220050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62273364197570188934169151910075220049999999 rfl
  have hInt45 : (2 : Int) * 62273364197570188934169151910075220050000000 ≤ (55719931016710401922225223288859594760178401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42613064654990827898337366046428344180535203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55719931016710401922225223288859594760178401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G013082P06LogDown_exact : rdn (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK) = q11EdgeS004G013082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogArgument = N3.frac (55719931016710401922225223288859594760178401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62273364197570188934169151910075220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55719931016710401922225223288859594760178401 : Int) * 1 * (62273364197570188934169151910075220050000000 : Int) = (55719931016710401922225223288859594760178401 : Int) * 31136682098785094467084575955037610025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK) = N3.frac (55719931016710401922225223288859594760178401) (62273364197570188934169151910075220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62273364197570188934169151910075220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (983802831935 : Int) * 62273364197570188934169151910075220050000000 ≤ (55719931016710401922225223288859594760178401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60493954928443674969861337421181730916866176 rfl
  have hInt18 : (55719931016710401922225223288859594760178401 : Int) * 1099511627776 < ((983802831935 : Int)+1) * 62273364197570188934169151910075220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1779409269126513964307814488893489133133823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK)) = N3.frac (983802831935) 1099511627776 := root129_rdn_cert (983802831935 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P06LogDown = N3.frac (983802831935) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (983802831935 : Int) * 1099511627776 = (983802831935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK)) = q11EdgeS004G013082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P06LogUp_exact : rup (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK) = q11EdgeS004G013082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogArgument = N3.frac (55719931016710401922225223288859594760178401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62273364197570188934169151910075220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55719931016710401922225223288859594760178401 : Int) * 1 * (62273364197570188934169151910075220050000000 : Int) = (55719931016710401922225223288859594760178401 : Int) * 31136682098785094467084575955037610025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK) = N3.frac (55719931016710401922225223288859594760178401) (62273364197570188934169151910075220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62273364197570188934169151910075220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((983802831936 : Int)-1) * 62273364197570188934169151910075220050000000 < (55719931016710401922225223288859594760178401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60493954928443674969861337421181730916866175 rfl
  have hInt18 : (55719931016710401922225223288859594760178401 : Int) * 1099511627776 ≤ (983802831936 : Int) * 62273364197570188934169151910075220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1779409269126513964307814488893489133133824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK)) = N3.frac (983802831936) 1099511627776 := root129_rup_cert (983802831936 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P06LogUp = N3.frac (15371919249) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (983802831936 : Int) * 17179869184 = (15371919249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P06LogArgument / pow2z q11EdgeS004G013082P06LogK)) = q11EdgeS004G013082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P06LogY_exact : logCoordinate q11EdgeS004G013082P06LogDown = q11EdgeS004G013082P06LogY := by
  have hBridge1 : q11EdgeS004G013082P06LogDown = N3.frac (983802831935) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((983802831935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-115708795841 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P06LogDown - (1 : Rat)) = N3.frac (-115708795841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((983802831935 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2083314459711 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P06LogDown + (1 : Rat)) = N3.frac (2083314459711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115708795841 : Int) * 1099511627776 * (2083314459711 : Int) = (-115708795841 : Int) * 1099511627776 * (2083314459711 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P06LogDown - (1 : Rat)) / (q11EdgeS004G013082P06LogDown + (1 : Rat))) = N3.frac (-115708795841) (2083314459711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P06LogDown = ((q11EdgeS004G013082P06LogDown - (1 : Rat)) / (q11EdgeS004G013082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P06LogDown = N3.frac (-115708795841) (2083314459711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt23 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115708795841 : Int) * 2083314459711 = (-115708795841 : Int) * 2083314459711 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P06LogDown = q11EdgeS004G013082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P06LogH0 : Rat := ((197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484 : Rat) / 197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795)
def q11EdgeS004G013082P06LogH1 : Rat := ((15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369 : Rat) / 45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395)
def q11EdgeS004G013082P06LogH2 : Rat := ((2103083963243287778572610919258792490825365937294726522115026131396969700384 : Rat) / 10492245503455105282993653964384927307345318955979377177362472587362188685995)
def q11EdgeS004G013082P06LogH3 : Rat := ((69236340846905922466232148843196132905479725542077 : Rat) / 483491432984849583091021005132805494323380143134319)
def q11EdgeS004G013082P06LogH4 : Rat := ((1772692120272780082752380 : Rat) / 15914063506150098088079577)
def q11EdgeS004G013082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P06LogP1 : Rat := ((13388525434974218897281 : Rat) / 4340199138040935842203521)
def q11EdgeS004G013082P06LogP2 : Rat := ((179252613322951597326009306349727407629192961 : Rat) / 18837328557851282458091727472706707571040784797441)
def q11EdgeS004G013082P06LogP3 : Rat := ((2399928172759936000036425382059105430702710745637725227009387239041 : Rat) / 81757757169780041166184316605596836161132355501138003979447838343081989761)
def q11EdgeS004G013082P06LogP4 : Rat := ((32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521 : Rat) / 354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481)
def q11EdgeS004G013082P06LogP5 : Rat := ((430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401 : Rat) / 1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601)
def q11EdgeS004G013082P06LogP6 : Rat := ((5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681 : Rat) / 6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121)
theorem q11EdgeS004G013082P06LogH6_exact : hsum (q11EdgeS004G013082P06LogY ^ 2) 6 0 = q11EdgeS004G013082P06LogH6 := by
  have hBridge1 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt2 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge6 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge8 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P06LogH5_exact : hsum (q11EdgeS004G013082P06LogY ^ 2) 5 1 = q11EdgeS004G013082P06LogH5 := by
  have hBridge1 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt2 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge6 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge8 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13388525434974218897281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4340199138040935842203521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH6)) = q11EdgeS004G013082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 5 0 q11EdgeS004G013082P06LogH6 q11EdgeS004G013082P06LogH5 q11EdgeS004G013082P06LogH6_exact hBridge32
theorem q11EdgeS004G013082P06LogH4_exact : hsum (q11EdgeS004G013082P06LogY ^ 2) 4 2 = q11EdgeS004G013082P06LogH4 := by
  have hBridge1 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt2 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge6 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge8 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogH4 = N3.frac (1772692120272780082752380) (15914063506150098088079577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47742190518450294264238731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13388525434974218897281 : Int) * (1 : Int) * (47742190518450294264238731 : Int) = (13388525434974218897281 : Int) * 4340199138040935842203521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH5) = N3.frac (13388525434974218897281) (47742190518450294264238731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47742190518450294264238731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15914063506150098088079577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47742190518450294264238731 + (13388525434974218897281 : Int) * 9) * (15914063506150098088079577 : Int) = (1772692120272780082752380 : Int) * 9 * 47742190518450294264238731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH5)) = N3.frac (1772692120272780082752380) (15914063506150098088079577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15914063506150098088079577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15914063506150098088079577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1772692120272780082752380 : Int) * 15914063506150098088079577 = (1772692120272780082752380 : Int) * 15914063506150098088079577 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH5)) = q11EdgeS004G013082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 4 1 q11EdgeS004G013082P06LogH5 q11EdgeS004G013082P06LogH4 q11EdgeS004G013082P06LogH5_exact hBridge32
theorem q11EdgeS004G013082P06LogH3_exact : hsum (q11EdgeS004G013082P06LogY ^ 2) 3 3 = q11EdgeS004G013082P06LogH3 := by
  have hBridge1 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt2 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge6 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge8 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogH3 = N3.frac (69236340846905922466232148843196132905479725542077) (483491432984849583091021005132805494323380143134319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P06LogH4 = N3.frac (1772692120272780082752380) (15914063506150098088079577) := rfl
  have hInt19 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15914063506150098088079577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69070204712121369013003000733257927760482877590617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13388525434974218897281 : Int) * (1772692120272780082752380 : Int) * (69070204712121369013003000733257927760482877590617 : Int) = (23733733540650493318449729991172163570978278780 : Int) * 4340199138040935842203521 * 15914063506150098088079577 := rfl
  have hBridge23 : ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH4) = N3.frac (23733733540650493318449729991172163570978278780) (69070204712121369013003000733257927760482877590617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69070204712121369013003000733257927760482877590617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (483491432984849583091021005132805494323380143134319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69070204712121369013003000733257927760482877590617 + (23733733540650493318449729991172163570978278780 : Int) * 7) * (483491432984849583091021005132805494323380143134319 : Int) = (69236340846905922466232148843196132905479725542077 : Int) * 7 * 69070204712121369013003000733257927760482877590617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH4)) = N3.frac (69236340846905922466232148843196132905479725542077) (483491432984849583091021005132805494323380143134319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (483491432984849583091021005132805494323380143134319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (483491432984849583091021005132805494323380143134319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69236340846905922466232148843196132905479725542077 : Int) * 483491432984849583091021005132805494323380143134319 = (69236340846905922466232148843196132905479725542077 : Int) * 483491432984849583091021005132805494323380143134319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH4)) = q11EdgeS004G013082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 3 2 q11EdgeS004G013082P06LogH4 q11EdgeS004G013082P06LogH3 q11EdgeS004G013082P06LogH4_exact hBridge32
theorem q11EdgeS004G013082P06LogH2_exact : hsum (q11EdgeS004G013082P06LogY ^ 2) 2 4 = q11EdgeS004G013082P06LogH2 := by
  have hBridge1 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt2 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge6 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge8 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogH2 = N3.frac (2103083963243287778572610919258792490825365937294726522115026131396969700384) (10492245503455105282993653964384927307345318955979377177362472587362188685995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P06LogH3 = N3.frac (69236340846905922466232148843196132905479725542077) (483491432984849583091021005132805494323380143134319) := rfl
  have hInt19 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483491432984849583091021005132805494323380143134319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2098449100691021056598730792876985461469063791195875435472494517472437737199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13388525434974218897281 : Int) * (69236340846905922466232148843196132905479725542077 : Int) * (2098449100691021056598730792876985461469063791195875435472494517472437737199 : Int) = (926972510453344394776025276361405871260429219770217328506322784906392637 : Int) * 4340199138040935842203521 * 483491432984849583091021005132805494323380143134319 := rfl
  have hBridge23 : ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH3) = N3.frac (926972510453344394776025276361405871260429219770217328506322784906392637) (2098449100691021056598730792876985461469063791195875435472494517472437737199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2098449100691021056598730792876985461469063791195875435472494517472437737199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10492245503455105282993653964384927307345318955979377177362472587362188685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2098449100691021056598730792876985461469063791195875435472494517472437737199 + (926972510453344394776025276361405871260429219770217328506322784906392637 : Int) * 5) * (10492245503455105282993653964384927307345318955979377177362472587362188685995 : Int) = (2103083963243287778572610919258792490825365937294726522115026131396969700384 : Int) * 5 * 2098449100691021056598730792876985461469063791195875435472494517472437737199 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH3)) = N3.frac (2103083963243287778572610919258792490825365937294726522115026131396969700384) (10492245503455105282993653964384927307345318955979377177362472587362188685995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10492245503455105282993653964384927307345318955979377177362472587362188685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10492245503455105282993653964384927307345318955979377177362472587362188685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2103083963243287778572610919258792490825365937294726522115026131396969700384 : Int) * 10492245503455105282993653964384927307345318955979377177362472587362188685995 = (2103083963243287778572610919258792490825365937294726522115026131396969700384 : Int) * 10492245503455105282993653964384927307345318955979377177362472587362188685995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH3)) = q11EdgeS004G013082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 2 3 q11EdgeS004G013082P06LogH3 q11EdgeS004G013082P06LogH2 q11EdgeS004G013082P06LogH3_exact hBridge32
theorem q11EdgeS004G013082P06LogH1_exact : hsum (q11EdgeS004G013082P06LogY ^ 2) 1 5 = q11EdgeS004G013082P06LogH1 := by
  have hBridge1 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt2 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge6 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge8 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogH1 = N3.frac (15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369) (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P06LogH2 = N3.frac (2103083963243287778572610919258792490825365937294726522115026131396969700384) (10492245503455105282993653964384927307345318955979377177362472587362188685995) := rfl
  have hInt19 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10492245503455105282993653964384927307345318955979377177362472587362188685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13388525434974218897281 : Int) * (2103083963243287778572610919258792490825365937294726522115026131396969700384 : Int) * (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) = (28157193133769143692760992464248416801492984050103186508385958298454319801688598800229069442255904 : Int) * 4340199138040935842203521 * 10492245503455105282993653964384927307345318955979377177362472587362188685995 := rfl
  have hBridge23 : ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH2) = N3.frac (28157193133769143692760992464248416801492984050103186508385958298454319801688598800229069442255904) (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 + (28157193133769143692760992464248416801492984050103186508385958298454319801688598800229069442255904 : Int) * 3) * (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) = (15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369 : Int) * 3 * 45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH2)) = N3.frac (15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369) (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369 : Int) * 45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 = (15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369 : Int) * 45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH2)) = q11EdgeS004G013082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 1 4 q11EdgeS004G013082P06LogH2 q11EdgeS004G013082P06LogH1 q11EdgeS004G013082P06LogH2_exact hBridge32
theorem q11EdgeS004G013082P06LogH0_exact : hsum (q11EdgeS004G013082P06LogY ^ 2) 0 6 = q11EdgeS004G013082P06LogH0 := by
  have hBridge1 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt2 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge6 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge8 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P06LogH0 = N3.frac (197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484) (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P06LogH1 = N3.frac (15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369) (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395) := rfl
  have hInt19 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13388525434974218897281 : Int) * (15207635489870346769438875638051056479308726604382540179076812636914719655077831668329102048226385369 : Int) * (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) = (203607814561945752962225009863793370039029976408177292878778686464135220066720560557402016895208573431966002782035732281689 : Int) * 4340199138040935842203521 * 45538434890209732877238343936760424187521700860997310977705280035848796005828429208586618936352388395 := rfl
  have hBridge23 : ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH1) = N3.frac (203607814561945752962225009863793370039029976408177292878778686464135220066720560557402016895208573431966002782035732281689) (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 + (203607814561945752962225009863793370039029976408177292878778686464135220066720560557402016895208573431966002782035732281689 : Int) * 1) * (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) = (197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484 : Int) * 1 * 197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH1)) = N3.frac (197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484) (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484 : Int) * 197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 = (197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484 : Int) * 197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P06LogY ^ 2) * q11EdgeS004G013082P06LogH1)) = q11EdgeS004G013082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 0 5 q11EdgeS004G013082P06LogH1 q11EdgeS004G013082P06LogH0 q11EdgeS004G013082P06LogH1_exact hBridge32
theorem q11EdgeS004G013082P06LogP0_exact : (q11EdgeS004G013082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P06LogP0 := by
  have hBridge1 : q11EdgeS004G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P06LogP1_exact : (q11EdgeS004G013082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P06LogP1 := by
  have hBridge1 : q11EdgeS004G013082P06LogP1 = N3.frac (13388525434974218897281) (4340199138040935842203521) := rfl
  have hBridge2 : q11EdgeS004G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt4 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge8 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge10 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13388525434974218897281 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 1 * 4340199138040935842203521 := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogP0 * (q11EdgeS004G013082P06LogY ^ 2)) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13388525434974218897281 : Int) * 4340199138040935842203521 = (13388525434974218897281 : Int) * 4340199138040935842203521 := rfl
  have hBridge19 : (q11EdgeS004G013082P06LogP0 * (q11EdgeS004G013082P06LogY ^ 2)) = q11EdgeS004G013082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 0 q11EdgeS004G013082P06LogP0 q11EdgeS004G013082P06LogP1 q11EdgeS004G013082P06LogP0_exact hBridge19
theorem q11EdgeS004G013082P06LogP2_exact : (q11EdgeS004G013082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P06LogP2 := by
  have hBridge1 : q11EdgeS004G013082P06LogP2 = N3.frac (179252613322951597326009306349727407629192961) (18837328557851282458091727472706707571040784797441) := rfl
  have hBridge2 : q11EdgeS004G013082P06LogP1 = N3.frac (13388525434974218897281) (4340199138040935842203521) := rfl
  have hBridge3 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt4 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge8 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge10 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge9.trans hBridge8
  have hInt11 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18837328557851282458091727472706707571040784797441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13388525434974218897281 : Int) * (13388525434974218897281 : Int) * (18837328557851282458091727472706707571040784797441 : Int) = (179252613322951597326009306349727407629192961 : Int) * 4340199138040935842203521 * 4340199138040935842203521 := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogP1 * (q11EdgeS004G013082P06LogY ^ 2)) = N3.frac (179252613322951597326009306349727407629192961) (18837328557851282458091727472706707571040784797441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18837328557851282458091727472706707571040784797441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18837328557851282458091727472706707571040784797441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179252613322951597326009306349727407629192961 : Int) * 18837328557851282458091727472706707571040784797441 = (179252613322951597326009306349727407629192961 : Int) * 18837328557851282458091727472706707571040784797441 := rfl
  have hBridge19 : (q11EdgeS004G013082P06LogP1 * (q11EdgeS004G013082P06LogY ^ 2)) = q11EdgeS004G013082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 1 q11EdgeS004G013082P06LogP1 q11EdgeS004G013082P06LogP2 q11EdgeS004G013082P06LogP1_exact hBridge19
theorem q11EdgeS004G013082P06LogP3_exact : (q11EdgeS004G013082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P06LogP3 := by
  have hBridge1 : q11EdgeS004G013082P06LogP3 = N3.frac (2399928172759936000036425382059105430702710745637725227009387239041) (81757757169780041166184316605596836161132355501138003979447838343081989761) := rfl
  have hBridge2 : q11EdgeS004G013082P06LogP2 = N3.frac (179252613322951597326009306349727407629192961) (18837328557851282458091727472706707571040784797441) := rfl
  have hBridge3 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt4 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge8 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge10 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge9.trans hBridge8
  have hInt11 : (18837328557851282458091727472706707571040784797441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81757757169780041166184316605596836161132355501138003979447838343081989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179252613322951597326009306349727407629192961 : Int) * (13388525434974218897281 : Int) * (81757757169780041166184316605596836161132355501138003979447838343081989761 : Int) = (2399928172759936000036425382059105430702710745637725227009387239041 : Int) * 18837328557851282458091727472706707571040784797441 * 4340199138040935842203521 := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogP2 * (q11EdgeS004G013082P06LogY ^ 2)) = N3.frac (2399928172759936000036425382059105430702710745637725227009387239041) (81757757169780041166184316605596836161132355501138003979447838343081989761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81757757169780041166184316605596836161132355501138003979447838343081989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81757757169780041166184316605596836161132355501138003979447838343081989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2399928172759936000036425382059105430702710745637725227009387239041 : Int) * 81757757169780041166184316605596836161132355501138003979447838343081989761 = (2399928172759936000036425382059105430702710745637725227009387239041 : Int) * 81757757169780041166184316605596836161132355501138003979447838343081989761 := rfl
  have hBridge19 : (q11EdgeS004G013082P06LogP2 * (q11EdgeS004G013082P06LogY ^ 2)) = q11EdgeS004G013082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 2 q11EdgeS004G013082P06LogP2 q11EdgeS004G013082P06LogP3 q11EdgeS004G013082P06LogP2_exact hBridge19
theorem q11EdgeS004G013082P06LogP4_exact : (q11EdgeS004G013082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P06LogP4 := by
  have hBridge1 : q11EdgeS004G013082P06LogP4 = N3.frac (32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521) (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481) := rfl
  have hBridge2 : q11EdgeS004G013082P06LogP3 = N3.frac (2399928172759936000036425382059105430702710745637725227009387239041) (81757757169780041166184316605596836161132355501138003979447838343081989761) := rfl
  have hBridge3 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt4 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge8 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge10 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge9.trans hBridge8
  have hInt11 : (81757757169780041166184316605596836161132355501138003979447838343081989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2399928172759936000036425382059105430702710745637725227009387239041 : Int) * (13388525434974218897281 : Int) * (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 : Int) = (32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521 : Int) * 81757757169780041166184316605596836161132355501138003979447838343081989761 * 4340199138040935842203521 := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogP3 * (q11EdgeS004G013082P06LogY ^ 2)) = N3.frac (32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521) (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521 : Int) * 354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 = (32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521 : Int) * 354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 := rfl
  have hBridge19 : (q11EdgeS004G013082P06LogP3 * (q11EdgeS004G013082P06LogY ^ 2)) = q11EdgeS004G013082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 3 q11EdgeS004G013082P06LogP3 q11EdgeS004G013082P06LogP4 q11EdgeS004G013082P06LogP3_exact hBridge19
theorem q11EdgeS004G013082P06LogP5_exact : (q11EdgeS004G013082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P06LogP5 := by
  have hBridge1 : q11EdgeS004G013082P06LogP5 = N3.frac (430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401) (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601) := rfl
  have hBridge2 : q11EdgeS004G013082P06LogP4 = N3.frac (32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521) (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481) := rfl
  have hBridge3 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt4 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge8 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge10 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge9.trans hBridge8
  have hInt11 : (354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32131499383107604490719696266433120661793428124580302175271298758425826902248036171947521 : Int) * (13388525434974218897281 : Int) * (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 : Int) = (430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401 : Int) * 354844947196439476965493589117613694967701565150628397228872311967652955889572175651324303400148481 * 4340199138040935842203521 := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogP4 * (q11EdgeS004G013082P06LogY ^ 2)) = N3.frac (430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401) (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401 : Int) * 1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 = (430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401 : Int) * 1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 := rfl
  have hBridge19 : (q11EdgeS004G013082P06LogP4 * (q11EdgeS004G013082P06LogY ^ 2)) = q11EdgeS004G013082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 4 q11EdgeS004G013082P06LogP4 q11EdgeS004G013082P06LogP5 q11EdgeS004G013082P06LogP4_exact hBridge19
theorem q11EdgeS004G013082P06LogP6_exact : (q11EdgeS004G013082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P06LogP6 := by
  have hBridge1 : q11EdgeS004G013082P06LogP6 = N3.frac (5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681) (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121) := rfl
  have hBridge2 : q11EdgeS004G013082P06LogP5 = N3.frac (430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401) (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601) := rfl
  have hBridge3 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hInt4 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge8 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge10 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge9.trans hBridge8
  have hInt11 : (1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430193396754594586579809492633809102535163952086262306744366663153523375546671577556810048201131628414821590401 : Int) * (13388525434974218897281 : Int) * (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 : Int) = (5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681 : Int) * 1540097733960168011359956319122781783323439045293048092998753617624769839868373052267759523441435383843691092547057621001601 * 4340199138040935842203521 := rfl
  have hBridge15 : (q11EdgeS004G013082P06LogP5 * (q11EdgeS004G013082P06LogY ^ 2)) = N3.frac (5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681) (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681 : Int) * 6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 = (5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681 : Int) * 6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 := rfl
  have hBridge19 : (q11EdgeS004G013082P06LogP5 * (q11EdgeS004G013082P06LogY ^ 2)) = q11EdgeS004G013082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06LogY ^ 2) 5 q11EdgeS004G013082P06LogP5 q11EdgeS004G013082P06LogP6 q11EdgeS004G013082P06LogP5_exact hBridge19
def q11EdgeS004G013082P06LogPositive : QI := ⟨((639862218987 : Rat) / 1099511627776), ((639862218989 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P06LogPositive_exact : logPos q11EdgeS004G013082P06LogArgument q11EdgeS004G013082P06LogK = q11EdgeS004G013082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P06LogArgument q11EdgeS004G013082P06LogK q11EdgeS004G013082P06LogDown q11EdgeS004G013082P06LogUp q11EdgeS004G013082P06LogY q11EdgeS004G013082P06LogH0 q11EdgeS004G013082P06LogP6 q11EdgeS004G013082P06LogPositive
    q11EdgeS004G013082P06LogDown_exact q11EdgeS004G013082P06LogUp_exact q11EdgeS004G013082P06LogY_exact q11EdgeS004G013082P06LogH0_exact q11EdgeS004G013082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P06LogDown = N3.frac (983802831935) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P06LogUp = N3.frac (15371919249) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G013082P06LogY = N3.frac (-115708795841) (2083314459711) := rfl
  have hBridge7 : q11EdgeS004G013082P06LogH0 = N3.frac (197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484) (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795) := rfl
  have hBridge8 : q11EdgeS004G013082P06LogP6 = N3.frac (5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681) (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (983802831935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983802831934 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2083314459711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2083314459710 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115708795841 : Int) * 1 < (0 : Int) * 2083314459711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115708795840 rfl
  have hBridge16 : q11EdgeS004G013082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082P06LogY) = N3.frac (115708795841) (2083314459711) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115708795841) (2083314459711))
  have hInt18 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115708795841 : Int) * (197849483672783507210823285963954122229880374122349349227718826281642931336507928934919874191879416166705656212987763760820484 : Int) * (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 : Int) = (-22892925513541369684049102941131928414187587879175620405069328688374767108076777219008380298561580225323619596288534369631915737806807044 : Int) * 2083314459711 * 197645875858221561457861060954090328859841344145941171934840047595178796116441208374362472174984207593273690210205728028538795 := rfl
  have hBridge22 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0) = N3.frac (-22892925513541369684049102941131928414187587879175620405069328688374767108076777219008380298561580225323619596288534369631915737806807044) (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22892925513541369684049102941131928414187587879175620405069328688374767108076777219008380298561580225323619596288534369631915737806807044 : Int) * (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 : Int) = (-45785851027082739368098205882263856828375175758351240810138657376749534216153554438016760597123160450647239192577068739263831475613614088 : Int) * 1 * 411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) = N3.frac (-45785851027082739368098205882263856828375175758351240810138657376749534216153554438016760597123160450647239192577068739263831475613614088) (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13925563128782011866702983560927385754626412209562615300296319554003563467039898352306045608512902899758376297019754552361972509768202358752745262043927415732031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115708795841 : Int) * (5759655234406845215386323325310382902805522048077347942770483189718070619956309187099190135084876907904162878386738094870812874599681 : Int) * (13925563128782011866702983560927385754626412209562615300296319554003563467039898352306045608512902899758376297019754552361972509768202358752745262043927415732031 : Int) = (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721 : Int) * 2083314459711 * 6684330857432719727055050326894143142988994363283224497604250984659892391668326083378786631476350543957267787707576773124044940004425134366908837121 := rfl
  have hBridge32 : ((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) = N3.frac (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721) (13925563128782011866702983560927385754626412209562615300296319554003563467039898352306045608512902899758376297019754552361972509768202358752745262043927415732031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2083314459711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115708795841 : Int) * (-115708795841 : Int) * (4340199138040935842203521 : Int) = (13388525434974218897281 : Int) * 2083314459711 * 2083314459711 := rfl
  have hBridge37 : (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) = N3.frac (13388525434974218897281) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082P06LogY ^ 2) = (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogY) := pow_two q11EdgeS004G013082P06LogY
  have hBridge39 : (q11EdgeS004G013082P06LogY ^ 2) = N3.frac (13388525434974218897281) (4340199138040935842203521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4340199138040935842203521 - (13388525434974218897281 : Int) * 1) * (4340199138040935842203521 : Int) = (4326810612605961623306240 : Int) * 1 * 4340199138040935842203521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2)) = N3.frac (4326810612605961623306240) (4340199138040935842203521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13925563128782011866702983560927385754626412209562615300296319554003563467039898352306045608512902899758376297019754552361972509768202358752745262043927415732031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4340199138040935842203521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13882605939442033097887778673978870661780220145807713076389233517280845977545281612240743145369966174185835988713489444777534374941973376341862460784936369520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4326810612605961623306240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721 : Int) * 4340199138040935842203521 * (13882605939442033097887778673978870661780220145807713076389233517280845977545281612240743145369966174185835988713489444777534374941973376341862460784936369520640 : Int) = (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721 : Int) * 13925563128782011866702983560927385754626412209562615300296319554003563467039898352306045608512902899758376297019754552361972509768202358752745262043927415732031 * (4326810612605961623306240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))) = N3.frac (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721) (13882605939442033097887778673978870661780220145807713076389233517280845977545281612240743145369966174185835988713489444777534374941973376341862460784936369520640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13882605939442033097887778673978870661780220145807713076389233517280845977545281612240743145369966174185835988713489444777534374941973376341862460784936369520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721 : Int) * (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) = (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721 : Int) * 1 * 13882605939442033097887778673978870661780220145807713076389233517280845977545281612240743145369966174185835988713489444777534374941973376341862460784936369520640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2)))) = N3.frac (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721) (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G013082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G013082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((15371919249 : Int) * 1099511627776 - (983802831935 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G013082P06LogUp - q11EdgeS004G013082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (983802831935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (983802831935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (983802831935 : Int) = (1 : Int) * 1099511627776 * (983802831935 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082P06LogUp - q11EdgeS004G013082P06LogDown) / q11EdgeS004G013082P06LogDown) = N3.frac (1) (983802831935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-45785851027082739368098205882263856828375175758351240810138657376749534216153554438016760597123160450647239192577068739263831475613614088 : Int) * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 - (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721 : Int) * 411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245) * (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) = (-771844309601989619869055622882623239269031051783682870590594739466162698610658464752655014276037086709119353119199765766620758428066082088999169447078204164289 : Int) * 411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) = N3.frac (-771844309601989619869055622882623239269031051783682870590594739466162698610658464752655014276037086709119353119199765766620758428066082088999169447078204164289) (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (661974236461736349958790715884154828156481749811540273494207073082010554196609573947941930073259648045818137584375831831814497706507366959660647429701632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-771844309601989619869055622882623239269031051783682870590594739466162698610658464752655014276037086709119353119199765766620758428066082088999169447078204164289 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320) * (661974236461736349958790715884154828156481749811540273494207073082010554196609573947941930073259648045818137584375831831814497706507366959660647429701632000000000000000000000 : Int) = (385236766173601954164725193305000037145783613658389488485422566884818104700557177529779773247718404395211688309868772308018738241466491965087857979922446530264367671923227919 : Int) * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) + ((q11EdgeS004G013082P06LogK : Rat) * L2.lo)) = N3.frac (385236766173601954164725193305000037145783613658389488485422566884818104700557177529779773247718404395211688309868772308018738241466491965087857979922446530264367671923227919) (661974236461736349958790715884154828156481749811540273494207073082010554196609573947941930073259648045818137584375831831814497706507366959660647429701632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-45785851027082739368098205882263856828375175758351240810138657376749534216153554438016760597123160450647239192577068739263831475613614088 : Int) * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 + (666442771632528651760023757591955323258261096788406039686751191320010703712944880069932862356977233343298141689261989661344176176768823432726721 : Int) * 411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245) * (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) = (-771844309601988286983512357825319719221515867873036354068401162654083325108275824731247588386276946843394639164733079170337379904086759400646815909431338710847 : Int) * 411758511077678230745914597695275931644130680524581445343021450252955438479767141068530922343301495492138441558025936305932708894227988245 * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) = N3.frac (-771844309601988286983512357825319719221515867873036354068401162654083325108275824731247588386276946843394639164733079170337379904086759400646815909431338710847) (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (983802831935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (126205508540382119071707078854353369652547455870979209785356668338916781614048014656734028594272419765325781715577176770704857954017939784926022370772148813824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-771844309601988286983512357825319719221515867873036354068401162654083325108275824731247588386276946843394639164733079170337379904086759400646815909431338710847 : Int) * 983802831935 + (1 : Int) * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320) * (126205508540382119071707078854353369652547455870979209785356668338916781614048014656734028594272419765325781715577176770704857954017939784926022370772148813824 : Int) = (-14033532901726049155327434098982332475109361559638909946698190159268992983706631644619798722645120897678341989366293171005819957797573882160837851944952016185 : Int) * 6941302969721016548943889336989435330890110072903856538194616758640422988772640806120371572684983087092917994356744722388767187470986688170931230392468184760320 * 983802831935 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) + ((q11EdgeS004G013082P06LogUp - q11EdgeS004G013082P06LogDown) / q11EdgeS004G013082P06LogDown)) = N3.frac (-14033532901726049155327434098982332475109361559638909946698190159268992983706631644619798722645120897678341989366293171005819957797573882160837851944952016185) (126205508540382119071707078854353369652547455870979209785356668338916781614048014656734028594272419765325781715577176770704857954017939784926022370772148813824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (126205508540382119071707078854353369652547455870979209785356668338916781614048014656734028594272419765325781715577176770704857954017939784926022370772148813824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (60179476041976031814435519625832257105134704528321843044927915734728232199691779449812902733932695276892557962215984711983136155137033359969149766336512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14033532901726049155327434098982332475109361559638909946698190159268992983706631644619798722645120897678341989366293171005819957797573882160837851944952016185 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 126205508540382119071707078854353369652547455870979209785356668338916781614048014656734028594272419765325781715577176770704857954017939784926022370772148813824) * (60179476041976031814435519625832257105134704528321843044927915734728232199691779449812902733932695276892557962215984711983136155137033359969149766336512000000000000000000000 : Int) = (35021524197661359468245912841087282000357298765140242330672428180672231419215659843027548899644711357585437324600464234481500655489799725622537027438150084161496831633291891 : Int) * 126205508540382119071707078854353369652547455870979209785356668338916781614048014656734028594272419765325781715577176770704857954017939784926022370772148813824 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) + ((q11EdgeS004G013082P06LogUp - q11EdgeS004G013082P06LogDown) / q11EdgeS004G013082P06LogDown)) + ((q11EdgeS004G013082P06LogK : Rat) * L2.hi)) = N3.frac (35021524197661359468245912841087282000357298765140242330672428180672231419215659843027548899644711357585437324600464234481500655489799725622537027438150084161496831633291891) (60179476041976031814435519625832257105134704528321843044927915734728232199691779449812902733932695276892557962215984711983136155137033359969149766336512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (661974236461736349958790715884154828156481749811540273494207073082010554196609573947941930073259648045818137584375831831814497706507366959660647429701632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (639862218987 : Int) * 661974236461736349958790715884154828156481749811540273494207073082010554196609573947941930073259648045818137584375831831814497706507366959660647429701632000000000000000000000 ≤ (385236766173601954164725193305000037145783613658389488485422566884818104700557177529779773247718404395211688309868772308018738241466491965087857979922446530264367671923227919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67715221161726257727272104624927167222604424894777490404837561388592261509579799903535023848804473094580428061621856341856229423026109487695967876011362567659861723939078144 rfl
  have hInt115 : (385236766173601954164725193305000037145783613658389488485422566884818104700557177529779773247718404395211688309868772308018738241466491965087857979922446530264367671923227919 : Int) * 1099511627776 < ((639862218987 : Int)+1) * 661974236461736349958790715884154828156481749811540273494207073082010554196609573947941930073259648045818137584375831831814497706507366959660647429701632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594259015300010092231518611259227660933877324916762783089369511693418292687029774044406906224455174951237709522753975489958268283481257471964679553690269432340138276060921855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) + ((q11EdgeS004G013082P06LogK : Rat) * L2.lo))) = N3.frac (639862218987) 1099511627776 := root129_rdn_cert (639862218987 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (60179476041976031814435519625832257105134704528321843044927915734728232199691779449812902733932695276892557962215984711983136155137033359969149766336512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((639862218989 : Int)-1) * 60179476041976031814435519625832257105134704528321843044927915734728232199691779449812902733932695276892557962215984711983136155137033359969149766336512000000000000000000000 < (35021524197661359468245912841087282000357298765140242330672428180672231419215659843027548899644711357585437324600464234481500655489799725622537027438150084161496831633291891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13246572252537972933046728344377730721956187363310821044292361238686470777555209892208089132339778797355479767010958815487905958232321277570502354508921413787375786751164415 rfl
  have hInt119 : (35021524197661359468245912841087282000357298765140242330672428180672231419215659843027548899644711357585437324600464234481500655489799725622537027438150084161496831633291891 : Int) * 1099511627776 ≤ (639862218989 : Int) * 60179476041976031814435519625832257105134704528321843044927915734728232199691779449812902733932695276892557962215984711983136155137033359969149766336512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46932903789438058881388791281454526383178517165011022000635554496041761422136569557604813601592916479537078195205025896495230196904712082398647411827590586212624213248835584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) + ((q11EdgeS004G013082P06LogUp - q11EdgeS004G013082P06LogDown) / q11EdgeS004G013082P06LogDown)) + ((q11EdgeS004G013082P06LogK : Rat) * L2.hi))) = N3.frac (639862218989) 1099511627776 := root129_rup_cert (639862218989 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082P06LogPositive.lo = N3.frac (639862218987) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G013082P06LogPositive.hi = N3.frac (639862218989) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (639862218987 : Int) * 1099511627776 = (639862218987 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) + ((q11EdgeS004G013082P06LogK : Rat) * L2.lo))) = q11EdgeS004G013082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (639862218989 : Int) * 1099511627776 = (639862218989 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082P06LogY * q11EdgeS004G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P06LogY) * q11EdgeS004G013082P06LogP6) / ((1 : Rat) - (q11EdgeS004G013082P06LogY ^ 2))))) + ((q11EdgeS004G013082P06LogUp - q11EdgeS004G013082P06LogDown) / q11EdgeS004G013082P06LogDown)) + ((q11EdgeS004G013082P06LogK : Rat) * L2.hi))) = q11EdgeS004G013082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082P06LogValue : QI := ⟨((639862218987 : Rat) / 1099511627776), ((639862218989 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P06LogValue_exact : logI q11EdgeS004G013082P06LogArgument = q11EdgeS004G013082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P06LogArgument q11EdgeS004G013082P06LogK q11EdgeS004G013082P06LogPositive q11EdgeS004G013082P06LogValue q11EdgeS004G013082P06LogK_exact q11EdgeS004G013082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P06LogArgument = N3.frac (55719931016710401922225223288859594760178401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (55719931016710401922225223288859594760178401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55719931016710401922225223288859594760178400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P06LogPositive.lo = N3.frac (639862218987) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G013082P06LogPositive.hi = N3.frac (639862218989) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G013082P06LogValue.lo = N3.frac (639862218987) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G013082P06LogValue.hi = N3.frac (639862218989) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (639862218987 : Int) * 1099511627776 = (639862218987 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G013082P06LogPositive.lo = q11EdgeS004G013082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (639862218989 : Int) * 1099511627776 = (639862218989 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G013082P06LogPositive.hi = q11EdgeS004G013082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P06AtanMagnitude : Rat := ((6364854925691067512049 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082P06AtanReduced : Rat := ((3899814456050000000000 : Rat) / 6364854925691067512049)
def q11EdgeS004G013082P06AtanRatio : Rat := ((1434773986408932487951 : Rat) / 16629524307432135024098)
def q11EdgeS004G013082P06AtanDown : Rat := ((47432225123 : Rat) / 549755813888)
def q11EdgeS004G013082P06AtanUp : Rat := ((94864450247 : Rat) / 1099511627776)
def q11EdgeS004G013082P06AtanIndex : Nat := 2
theorem q11EdgeS004G013082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P06AtanArgument = q11EdgeS004G013082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P06AtanArgument = N3.frac (6364854925691067512049) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (6364854925691067512049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6364854925691067512049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P06AtanMagnitude = N3.frac (6364854925691067512049) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6364854925691067512049 : Int) * 3899814456050000000000 = (6364854925691067512049 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082P06AtanArgument = q11EdgeS004G013082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P06AtanMagnitude = q11EdgeS004G013082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P06AtanMagnitude = N3.frac (6364854925691067512049) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (6364854925691067512049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2465040469641067512048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (6364854925691067512049 : Int) = (3899814456050000000000 : Int) * 1 * (6364854925691067512049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P06AtanMagnitude) = N3.frac (3899814456050000000000) (6364854925691067512049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P06AtanReduced = N3.frac (3899814456050000000000) (6364854925691067512049) := rfl
  have hInt14 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 6364854925691067512049 = (3899814456050000000000 : Int) * 6364854925691067512049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P06AtanMagnitude) = q11EdgeS004G013082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P06AtanIndex_exact : atIdx q11EdgeS004G013082P06AtanReduced = q11EdgeS004G013082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P06AtanReduced = N3.frac (3899814456050000000000) (6364854925691067512049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6364854925691067512049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6364854925691067512048 rfl
  have hInt12 : (1 : Int) * 6364854925691067512049 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24833660722708932487951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6364854925691067512049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6364854925691067512048 rfl
  have hInt24 : (3 : Int) * 6364854925691067512049 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12103950871326797463853 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6364854925691067512049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6364854925691067512048 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3899814456050000000000 : Int) * 8 < (5 : Int) * 6364854925691067512049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625758980055337560244 rfl
  have hBridge37 : q11EdgeS004G013082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G013082P06AtanIndex]
theorem q11EdgeS004G013082P06AtanRatio_exact : (q11EdgeS004G013082P06AtanReduced - (q11EdgeS004G013082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P06AtanReduced * ((q11EdgeS004G013082P06AtanIndex : Rat) / 4)) = q11EdgeS004G013082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P06AtanReduced = N3.frac (3899814456050000000000) (6364854925691067512049) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G013082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12729709851382135024098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 2 - (1 : Int) * 6364854925691067512049) * (12729709851382135024098 : Int) = (1434773986408932487951 : Int) * 6364854925691067512049 * 2 := rfl
  have hBridge16 : (q11EdgeS004G013082P06AtanReduced - ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1434773986408932487951) (12729709851382135024098) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (6364854925691067512049 : Int) = (1949907228025000000000 : Int) * 6364854925691067512049 * 2 := rfl
  have hBridge22 : (q11EdgeS004G013082P06AtanReduced * ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1949907228025000000000) (6364854925691067512049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6364854925691067512049 + (1949907228025000000000 : Int) * 1) * (6364854925691067512049 : Int) = (8314762153716067512049 : Int) * 1 * 6364854925691067512049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P06AtanReduced * ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8314762153716067512049) (6364854925691067512049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12729709851382135024098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6364854925691067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16629524307432135024098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8314762153716067512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1434773986408932487951 : Int) * 6364854925691067512049 * (16629524307432135024098 : Int) = (1434773986408932487951 : Int) * 12729709851382135024098 * (8314762153716067512049 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P06AtanReduced - ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P06AtanReduced * ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1434773986408932487951) (16629524307432135024098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P06AtanRatio = N3.frac (1434773986408932487951) (16629524307432135024098) := rfl
  have hInt35 : (16629524307432135024098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16629524307432135024098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1434773986408932487951 : Int) * 16629524307432135024098 = (1434773986408932487951 : Int) * 16629524307432135024098 := rfl
  have hBridge38 : ((q11EdgeS004G013082P06AtanReduced - ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P06AtanReduced * ((q11EdgeS004G013082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P06AtanDown_exact : rdn q11EdgeS004G013082P06AtanRatio = q11EdgeS004G013082P06AtanDown := by
  have hBridge1 : q11EdgeS004G013082P06AtanRatio = N3.frac (1434773986408932487951) (16629524307432135024098) := rfl
  have hInt2 : 0 < (16629524307432135024098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94864450246 : Int) * 16629524307432135024098 ≤ (1434773986408932487951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10102479598394784898868 rfl
  have hInt4 : (1434773986408932487951 : Int) * 1099511627776 < ((94864450246 : Int)+1) * 16629524307432135024098 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6527044709037350125229 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P06AtanRatio) = N3.frac (94864450246) 1099511627776 := root129_rdn_cert (94864450246 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94864450246 : Int) * 549755813888 = (47432225123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P06AtanRatio) = q11EdgeS004G013082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P06AtanUp_exact : rup q11EdgeS004G013082P06AtanRatio = q11EdgeS004G013082P06AtanUp := by
  have hBridge1 : q11EdgeS004G013082P06AtanRatio = N3.frac (1434773986408932487951) (16629524307432135024098) := rfl
  have hInt2 : 0 < (16629524307432135024098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94864450247 : Int)-1) * 16629524307432135024098 < (1434773986408932487951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10102479598394784898867 rfl
  have hInt4 : (1434773986408932487951 : Int) * 1099511627776 ≤ (94864450247 : Int) * 16629524307432135024098 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6527044709037350125230 rfl
  have hBridge5 : (rup q11EdgeS004G013082P06AtanRatio) = N3.frac (94864450247) 1099511627776 := root129_rup_cert (94864450247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P06AtanUp = N3.frac (94864450247) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94864450247 : Int) * 1099511627776 = (94864450247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P06AtanRatio) = q11EdgeS004G013082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P06AtanH0 : Rat := ((8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G013082P06AtanH1 : Rat := ((9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G013082P06AtanH2 : Rat := ((19030500362741034035363028374214707895634215973610157783746982402055234237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G013082P06AtanH3 : Rat := ((8991002949233321569495589272813868549603265136495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G013082P06AtanH4 : Rat := ((3304297660119159659155823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G013082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P06AtanP1 : Rat := ((2249815980118952365129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G013082P06AtanP2 : Rat := ((5061671944398602263866187588009782935186641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G013082P06AtanP3 : Rat := ((11387830426627744712203643339990722793080356726453534661995041689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G013082P06AtanP4 : Rat := ((25620522872711926927811617133699547996405085532430768318003015501044682018577504862881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G013082P06AtanP5 : Rat := ((57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G013082P06AtanP6 : Rat := ((129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G013082P06AtanH6_exact : hsum (-q11EdgeS004G013082P06AtanDown ^ 2) 6 0 = q11EdgeS004G013082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge8 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (-2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P06AtanH5_exact : hsum (-q11EdgeS004G013082P06AtanDown ^ 2) 5 1 = q11EdgeS004G013082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge8 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (-2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2249815980118952365129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH6)) = q11EdgeS004G013082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P06AtanDown ^ 2) 5 0 q11EdgeS004G013082P06AtanH6 q11EdgeS004G013082P06AtanH5 q11EdgeS004G013082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fba7f60c57a84c58 : q11EdgeS004G013082P06AtanH4 = N3.frac (3304297660119159659155823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanH4_exact : hsum (-q11EdgeS004G013082P06AtanDown ^ 2) 4 2 = q11EdgeS004G013082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge8 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (-2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P06AtanH4 = N3.frac (3304297660119159659155823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fba7f60c57a84c58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2249815980118952365129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2249815980118952365129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH5) = N3.frac (-2249815980118952365129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2249815980118952365129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304297660119159659155823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH5)) = N3.frac (3304297660119159659155823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304297660119159659155823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304297660119159659155823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH5)) = q11EdgeS004G013082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P06AtanDown ^ 2) 4 1 q11EdgeS004G013082P06AtanH5 q11EdgeS004G013082P06AtanH4 q11EdgeS004G013082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7c14d3c1e54b394 : q11EdgeS004G013082P06AtanH3 = N3.frac (8991002949233321569495589272813868549603265136495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanH3_exact : hsum (-q11EdgeS004G013082P06AtanDown ^ 2) 3 3 = q11EdgeS004G013082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge8 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (-2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P06AtanH3 = N3.frac (8991002949233321569495589272813868549603265136495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c7c14d3c1e54b394
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P06AtanH4 = N3.frac (3304297660119159659155823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fba7f60c57a84c58
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2249815980118952365129 : Int) * (3304297660119159659155823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7434061678805748127101518516876090645402496167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH4) = N3.frac (-7434061678805748127101518516876090645402496167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7434061678805748127101518516876090645402496167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8991002949233321569495589272813868549603265136495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH4)) = N3.frac (8991002949233321569495589272813868549603265136495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8991002949233321569495589272813868549603265136495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8991002949233321569495589272813868549603265136495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH4)) = q11EdgeS004G013082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P06AtanDown ^ 2) 3 2 q11EdgeS004G013082P06AtanH4 q11EdgeS004G013082P06AtanH3 q11EdgeS004G013082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e55d6279c59c1b5 : q11EdgeS004G013082P06AtanH2 = N3.frac (19030500362741034035363028374214707895634215973610157783746982402055234237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanH2_exact : hsum (-q11EdgeS004G013082P06AtanDown ^ 2) 2 4 = q11EdgeS004G013082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge8 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (-2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P06AtanH2 = N3.frac (19030500362741034035363028374214707895634215973610157783746982402055234237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e55d6279c59c1b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P06AtanH3 = N3.frac (8991002949233321569495589272813868549603265136495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c7c14d3c1e54b394
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2249815980118952365129 : Int) * (8991002949233321569495589272813868549603265136495 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20228102112481756681222975203441331712051619449230749432706949263282855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH3) = N3.frac (-20228102112481756681222975203441331712051619449230749432706949263282855) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20228102112481756681222975203441331712051619449230749432706949263282855 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19030500362741034035363028374214707895634215973610157783746982402055234237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH3)) = N3.frac (19030500362741034035363028374214707895634215973610157783746982402055234237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19030500362741034035363028374214707895634215973610157783746982402055234237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19030500362741034035363028374214707895634215973610157783746982402055234237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH3)) = q11EdgeS004G013082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P06AtanDown ^ 2) 2 3 q11EdgeS004G013082P06AtanH3 q11EdgeS004G013082P06AtanH2 q11EdgeS004G013082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47173a6ad6238d2e : q11EdgeS004G013082P06AtanH1 = N3.frac (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanH1_exact : hsum (-q11EdgeS004G013082P06AtanDown ^ 2) 1 5 = q11EdgeS004G013082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge8 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (-2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P06AtanH1 = N3.frac (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_47173a6ad6238d2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P06AtanH2 = N3.frac (19030500362741034035363028374214707895634215973610157783746982402055234237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e55d6279c59c1b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2249815980118952365129 : Int) * (19030500362741034035363028374214707895634215973610157783746982402055234237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-42815123825754298002219964765347189023866806514442951755713865001918223301486918962985245721573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH2) = N3.frac (-42815123825754298002219964765347189023866806514442951755713865001918223301486918962985245721573) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-42815123825754298002219964765347189023866806514442951755713865001918223301486918962985245721573 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH2)) = N3.frac (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH2)) = q11EdgeS004G013082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P06AtanDown ^ 2) 1 4 q11EdgeS004G013082P06AtanH2 q11EdgeS004G013082P06AtanH1 q11EdgeS004G013082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ecd7a04f0ac065aa : q11EdgeS004G013082P06AtanH0 = N3.frac (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanH0_exact : hsum (-q11EdgeS004G013082P06AtanDown ^ 2) 0 6 = q11EdgeS004G013082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge8 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (-2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P06AtanH0 = N3.frac (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecd7a04f0ac065aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P06AtanH1 = N3.frac (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_47173a6ad6238d2e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2249815980118952365129 : Int) * (9594157635895539237803444373616811765531303987711861537653790264039737180122887437585925732449307 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-21585089165018053530137438871121735181808648589258212531586664126476305104319450656437242883523143664563646729747015603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH1) = N3.frac (-21585089165018053530137438871121735181808648589258212531586664126476305104319450656437242883523143664563646729747015603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-21585089165018053530137438871121735181808648589258212531586664126476305104319450656437242883523143664563646729747015603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH1)) = N3.frac (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P06AtanDown ^ 2)) * q11EdgeS004G013082P06AtanH1)) = q11EdgeS004G013082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P06AtanDown ^ 2) 0 5 q11EdgeS004G013082P06AtanH1 q11EdgeS004G013082P06AtanH0 q11EdgeS004G013082P06AtanH1_exact hBridge33
theorem q11EdgeS004G013082P06AtanP0_exact : (q11EdgeS004G013082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d43e0a76e1aa4da : q11EdgeS004G013082P06AtanP1 = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanP1_exact : (q11EdgeS004G013082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P06AtanP1 = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d43e0a76e1aa4da
  have hBridge2 : q11EdgeS004G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge10 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2249815980118952365129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06AtanP0 * (q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2249815980118952365129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2249815980118952365129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P06AtanP0 * (q11EdgeS004G013082P06AtanDown ^ 2)) = q11EdgeS004G013082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06AtanDown ^ 2) 0 q11EdgeS004G013082P06AtanP0 q11EdgeS004G013082P06AtanP1 q11EdgeS004G013082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_44b10b4b07fcd8d3 : q11EdgeS004G013082P06AtanP2 = N3.frac (5061671944398602263866187588009782935186641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanP2_exact : (q11EdgeS004G013082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P06AtanP2 = N3.frac (5061671944398602263866187588009782935186641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44b10b4b07fcd8d3
  have hBridge2 : q11EdgeS004G013082P06AtanP1 = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d43e0a76e1aa4da
  have hBridge3 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge10 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2249815980118952365129 : Int) * (2249815980118952365129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5061671944398602263866187588009782935186641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06AtanP1 * (q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (5061671944398602263866187588009782935186641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5061671944398602263866187588009782935186641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5061671944398602263866187588009782935186641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P06AtanP1 * (q11EdgeS004G013082P06AtanDown ^ 2)) = q11EdgeS004G013082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06AtanDown ^ 2) 1 q11EdgeS004G013082P06AtanP1 q11EdgeS004G013082P06AtanP2 q11EdgeS004G013082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b61614a1dedff23c : q11EdgeS004G013082P06AtanP3 = N3.frac (11387830426627744712203643339990722793080356726453534661995041689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanP3_exact : (q11EdgeS004G013082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P06AtanP3 = N3.frac (11387830426627744712203643339990722793080356726453534661995041689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b61614a1dedff23c
  have hBridge2 : q11EdgeS004G013082P06AtanP2 = N3.frac (5061671944398602263866187588009782935186641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44b10b4b07fcd8d3
  have hBridge3 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge10 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5061671944398602263866187588009782935186641 : Int) * (2249815980118952365129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11387830426627744712203643339990722793080356726453534661995041689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06AtanP2 * (q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (11387830426627744712203643339990722793080356726453534661995041689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11387830426627744712203643339990722793080356726453534661995041689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11387830426627744712203643339990722793080356726453534661995041689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P06AtanP2 * (q11EdgeS004G013082P06AtanDown ^ 2)) = q11EdgeS004G013082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06AtanDown ^ 2) 2 q11EdgeS004G013082P06AtanP2 q11EdgeS004G013082P06AtanP3 q11EdgeS004G013082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01f6dc3084a37def : q11EdgeS004G013082P06AtanP4 = N3.frac (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanP4_exact : (q11EdgeS004G013082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P06AtanP4 = N3.frac (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_01f6dc3084a37def
  have hBridge2 : q11EdgeS004G013082P06AtanP3 = N3.frac (11387830426627744712203643339990722793080356726453534661995041689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b61614a1dedff23c
  have hBridge3 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge10 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11387830426627744712203643339990722793080356726453534661995041689 : Int) * (2249815980118952365129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06AtanP3 * (q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P06AtanP3 * (q11EdgeS004G013082P06AtanDown ^ 2)) = q11EdgeS004G013082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06AtanDown ^ 2) 3 q11EdgeS004G013082P06AtanP3 q11EdgeS004G013082P06AtanP4 q11EdgeS004G013082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a90f555fb6aa220a : q11EdgeS004G013082P06AtanP5 = N3.frac (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanP5_exact : (q11EdgeS004G013082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P06AtanP5 = N3.frac (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a90f555fb6aa220a
  have hBridge2 : q11EdgeS004G013082P06AtanP4 = N3.frac (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_01f6dc3084a37def
  have hBridge3 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge10 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25620522872711926927811617133699547996405085532430768318003015501044682018577504862881 : Int) * (2249815980118952365129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06AtanP4 * (q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P06AtanP4 * (q11EdgeS004G013082P06AtanDown ^ 2)) = q11EdgeS004G013082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06AtanDown ^ 2) 4 q11EdgeS004G013082P06AtanP4 q11EdgeS004G013082P06AtanP5 q11EdgeS004G013082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_70837d718445fa9a : q11EdgeS004G013082P06AtanP6 = N3.frac (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanP6_exact : (q11EdgeS004G013082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P06AtanP6 = N3.frac (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70837d718445fa9a
  have hBridge2 : q11EdgeS004G013082P06AtanP5 = N3.frac (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a90f555fb6aa220a
  have hBridge3 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47432225123 : Int) * (47432225123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2249815980118952365129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P06AtanDown ^ 2) = (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanDown) := pow_two q11EdgeS004G013082P06AtanDown
  have hBridge10 : (q11EdgeS004G013082P06AtanDown ^ 2) = N3.frac (2249815980118952365129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57641461778030420930333607779389254307304925027980188919167086086315132183417641205454914758015193790876649 : Int) * (2249815980118952365129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P06AtanP5 * (q11EdgeS004G013082P06AtanDown ^ 2)) = N3.frac (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P06AtanP5 * (q11EdgeS004G013082P06AtanDown ^ 2)) = q11EdgeS004G013082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P06AtanDown ^ 2) 5 q11EdgeS004G013082P06AtanP5 q11EdgeS004G013082P06AtanP6 q11EdgeS004G013082P06AtanP5_exact hBridge19
def q11EdgeS004G013082P06AtanSeries : QI := ⟨((1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197 : Rat) / (45045 * 2 ^ 507)), ((1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G013082P06AtanShifted : QI := ⟨((989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G013082P06AtanPositive : QI := ⟨((367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G013082P06AtanValue : QI := ⟨((1122692783699 : Rat) / 1099511627776), ((1122692783701 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b657f15c4dab3d32 : q11EdgeS004G013082P06AtanSeries.lo = N3.frac (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92d802254c6a80ea : q11EdgeS004G013082P06AtanSeries.hi = N3.frac (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanSeries_exact : atser q11EdgeS004G013082P06AtanRatio = q11EdgeS004G013082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P06AtanRatio q11EdgeS004G013082P06AtanDown q11EdgeS004G013082P06AtanUp q11EdgeS004G013082P06AtanH0 q11EdgeS004G013082P06AtanP6 q11EdgeS004G013082P06AtanSeries
    q11EdgeS004G013082P06AtanDown_exact q11EdgeS004G013082P06AtanUp_exact q11EdgeS004G013082P06AtanH0_exact q11EdgeS004G013082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P06AtanDown = N3.frac (47432225123) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082P06AtanUp = N3.frac (94864450247) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082P06AtanH0 = N3.frac (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecd7a04f0ac065aa
  have hBridge7 : q11EdgeS004G013082P06AtanP6 = N3.frac (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70837d718445fa9a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47432225123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47432225123 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47432225123 : Int) * (8716203804947421656584862493736726062232674332029159240552626881199054954942901974530790441799755748840714176400692500557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (413428941094215285193538793156919568076801516923150730498307909158054950797700348066865664530582643965426201083135180539517426893511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanH0) = N3.frac (413428941094215285193538793156919568076801516923150730498307909158054950797700348066865664530582643965426201083135180539517426893511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47432225123 : Int) * (129682681825628642143180589694096866165212236519633347567629308540718606792763633411578724647891604800354057140193072820847972721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6151138158907598385132146929614296260117148513673570951245897830116191569589281667305446582336023506192141108380043401723593689860634869683 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanP6) = N3.frac (6151138158907598385132146929614296260117148513673570951245897830116191569589281667305446582336023506192141108380043401723593689860634869683) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6151138158907598385132146929614296260117148513673570951245897830116191569589281667305446582336023506192141108380043401723593689860634869683 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6151138158907598385132146929614296260117148513673570951245897830116191569589281667305446582336023506192141108380043401723593689860634869683 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanP6) / (13 : Rat)) = N3.frac (6151138158907598385132146929614296260117148513673570951245897830116191569589281667305446582336023506192141108380043401723593689860634869683) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((413428941094215285193538793156919568076801516923150730498307909158054950797700348066865664530582643965426201083135180539517426893511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6151138158907598385132146929614296260117148513673570951245897830116191569589281667305446582336023506192141108380043401723593689860634869683 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanH0) - ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanP6) / (13 : Rat))) = N3.frac (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((413428941094215285193538793156919568076801516923150730498307909158054950797700348066865664530582643965426201083135180539517426893511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6151138158907598385132146929614296260117148513673570951245897830116191569589281667305446582336023506192141108380043401723593689860634869683 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1624365994760401804401456183335471575429262108214070848833510436980635496823883958281830119332414990688989813336987421811145486704063563533014125717388029387 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanH0) + ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanP6) / (13 : Rat))) = N3.frac (1624365994760401804401456183335471575429262108214070848833510436980635496823883958281830119332414990688989813336987421811145486704063563533014125717388029387) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94864450247 : Int) * 549755813888 - (47432225123 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G013082P06AtanUp - q11EdgeS004G013082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1624365994760401804401456183335471575429262108214070848833510436980635496823883958281830119332414990688989813336987421811145486704063563533014125717388029387 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanH0) + ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P06AtanUp - q11EdgeS004G013082P06AtanDown)) = N3.frac (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082P06AtanSeries.lo = N3.frac (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b657f15c4dab3d32
  have hBridge52 : q11EdgeS004G013082P06AtanSeries.hi = N3.frac (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92d802254c6a80ea
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanH0) - ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanP6) / (13 : Rat))) = q11EdgeS004G013082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanH0) + ((q11EdgeS004G013082P06AtanDown * q11EdgeS004G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P06AtanUp - q11EdgeS004G013082P06AtanDown)) = q11EdgeS004G013082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7a8b29b67b7f99a : q11EdgeS004G013082P06AtanShifted.lo = N3.frac (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61ee5ef335499c05 : q11EdgeS004G013082P06AtanShifted.hi = N3.frac (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanShifted_exact : atanS q11EdgeS004G013082P06AtanReduced = q11EdgeS004G013082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P06AtanReduced q11EdgeS004G013082P06AtanRatio q11EdgeS004G013082P06AtanIndex q11EdgeS004G013082P06AtanSeries q11EdgeS004G013082P06AtanShifted
    q11EdgeS004G013082P06AtanIndex_exact q11EdgeS004G013082P06AtanRatio_exact q11EdgeS004G013082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P06AtanSeries.lo = N3.frac (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b657f15c4dab3d32
  have hBridge9 : q11EdgeS004G013082P06AtanSeries.hi = N3.frac (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92d802254c6a80ea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1624365994760359177014014953678662609651039881140988236994310679133943362751921253074252865610460563944174224694089510273264413003289619028743391517741126197 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G013082P06AtanSeries.lo) = N3.frac (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1624365994777567229627162222161470604630438033048353759397028945951637782620554474636216879874202000993249456383971602000643016163087666812368805992244211147 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G013082P06AtanSeries.hi) = N3.frac (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P06AtanShifted.lo = N3.frac (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7a8b29b67b7f99a
  have hBridge21 : q11EdgeS004G013082P06AtanShifted.hi = N3.frac (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61ee5ef335499c05
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G013082P06AtanSeries.lo) = q11EdgeS004G013082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G013082P06AtanSeries.hi) = q11EdgeS004G013082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a078887f9a89d65c : q11EdgeS004G013082P06AtanPositive.lo = N3.frac (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_783eaba342de3c60 : q11EdgeS004G013082P06AtanPositive.hi = N3.frac (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P06AtanPositive_exact : atanP q11EdgeS004G013082P06AtanMagnitude = q11EdgeS004G013082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P06AtanMagnitude q11EdgeS004G013082P06AtanReduced q11EdgeS004G013082P06AtanShifted q11EdgeS004G013082P06AtanPositive
    q11EdgeS004G013082P06AtanReduced_exact q11EdgeS004G013082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P06AtanMagnitude = N3.frac (6364854925691067512049) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (6364854925691067512049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2465040469641067512048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P06AtanShifted.lo = N3.frac (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7a8b29b67b7f99a
  have hBridge24 : q11EdgeS004G013082P06AtanShifted.hi = N3.frac (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61ee5ef335499c05
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (197888534210067289472753832880579047642114233463638932655745845761874599059993149448109857509085623374931964441860446063646718109938579856912470861928809130634039313179743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P06AtanShifted.hi) = N3.frac (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (989442671048695359580716638585578109654525120056599297707649698774250345047695582407434856291832797755145452716064630289192977416484303194374564491490178969796634755287589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P06AtanShifted.lo) = N3.frac (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P06AtanPositive.lo = N3.frac (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a078887f9a89d65c
  have hBridge46 : q11EdgeS004G013082P06AtanPositive.hi = N3.frac (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_783eaba342de3c60
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P06AtanShifted.hi) = q11EdgeS004G013082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P06AtanShifted.lo) = q11EdgeS004G013082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P06AtanValue_exact : atanI q11EdgeS004G013082P06AtanArgument = q11EdgeS004G013082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P06AtanArgument q11EdgeS004G013082P06AtanMagnitude q11EdgeS004G013082P06AtanPositive q11EdgeS004G013082P06AtanValue
    q11EdgeS004G013082P06AtanMagnitude_exact q11EdgeS004G013082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P06AtanArgument = N3.frac (6364854925691067512049) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (6364854925691067512049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6364854925691067512049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P06AtanPositive.lo = N3.frac (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a078887f9a89d65c
  have hBridge10 : q11EdgeS004G013082P06AtanPositive.hi = N3.frac (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_783eaba342de3c60
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1122692783699 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 245619738717395653463793528816096234260094603447936351307816057357926899628879490275383588590533606070253441847798523968956816877675112961668024693681593553964986875772928 rfl
  have hInt13 : (367574673271878436356664346510666031872764497345245993073936339947906093180844293242529936135931157667223231505352764249103018595621285753612523571142844779119010484968353 : Int) * 1099511627776 < ((1122692783699 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114365319712003053896421632056948696920566141093103329947737799272664767507469546161913533745453583282436232679852705031556345527377151516083888209793606446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P06AtanPositive.lo) = N3.frac (1122692783699) 1099511627776 := root129_rdn_cert (1122692783699 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1122692783701 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1232568511002568477243178735143209474232400423350780067770664783634937546048541330784187248515693940154855722585279887641621449250229445280009110272788016577758799956279295 rfl
  have hInt17 : (1837873366361033269575373884831382255603873913009651454220277748388179108187880477461528903611659833366562955078401101008372947974506305583263236733994397190912412058039771 : Int) * 1099511627776 ≤ (1122692783701 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 567356781144425059557897069222015181670903299354418338507104499518020789633203851402298363164242006608592650052976257360944362775031877108750454244587983422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G013082P06AtanPositive.hi) = N3.frac (1122692783701) 1099511627776 := root129_rup_cert (1122692783701 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P06AtanValue.lo = N3.frac (1122692783699) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082P06AtanValue.hi = N3.frac (1122692783701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122692783699 : Int) * 1099511627776 = (1122692783699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P06AtanPositive.lo) = q11EdgeS004G013082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1122692783701 : Int) * 1099511627776 = (1122692783701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P06AtanPositive.hi) = q11EdgeS004G013082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P06 : EV := ⟨⟨((-26147881289 : Rat) / 274877906944), ((-3268485161 : Rat) / 34359738368)⟩, ⟨((639862218987 : Rat) / 2199023255552), ((639862218989 : Rat) / 2199023255552)⟩, ⟨((1122692783699 : Rat) / 1099511627776), ((1122692783701 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082P06AtU_exact : edge q11EdgeS004G013082P06U q11EdgeS004G013082Y = q11EdgeS004G013082P06 := by
  refine q11Edge082_exact q11EdgeS004G013082P06U q11EdgeS004G013082Y q11EdgeS004G013082P06LogArgument q11EdgeS004G013082P06AtanArgument q11EdgeS004G013082P06LogValue q11EdgeS004G013082P06AtanValue q11EdgeS004G013082P06
    q11EdgeS004G013082P06LogArgument_exact q11EdgeS004G013082P06AtanArgument_exact q11EdgeS004G013082P06LogValue_exact q11EdgeS004G013082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P06U = N3.frac (6364854925691067512049) (5580025277611661005000) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (5580025277611661005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580025277611661004999 rfl
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (6364854925691067512049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6364854925691067512049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P06LogValue.lo = N3.frac (639862218987) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G013082P06LogValue.hi = N3.frac (639862218989) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (639862218987 : Int) * (2199023255552 : Int) = (639862218987 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.lo) = N3.frac (639862218987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (639862218989 : Int) * (2199023255552 : Int) = (639862218989 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.hi) = N3.frac (639862218989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P06AtanValue.lo = N3.frac (1122692783699) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082P06AtanValue.hi = N3.frac (1122692783701) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((639862218987 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1559161036565 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1559161036565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2454121070407209472482661629952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6364854925691067512049 : Int) * (-1559161036565 : Int) * (2454121070407209472482661629952000 : Int) = (-1984766760705266174209542893414337 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1984766760705266174209542893414337) (2454121070407209472482661629952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1122692783699 : Int) * (9586410431278162001885396992 : Int) = (6841083668081837487388984375 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.lo) = N3.frac (6841083668081837487388984375) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2454121070407209472482661629952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2454121070407209472482661629952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1984766760705266174209542893414337 : Int) * 9586410431278162001885396992 + (6841083668081837487388984375 : Int) * 2454121070407209472482661629952000) * (2454121070407209472482661629952000 : Int) = (-233449341676315777437962893414337 : Int) * 2454121070407209472482661629952000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.lo)) = N3.frac (-233449341676315777437962893414337) (2454121070407209472482661629952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((639862218989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1559161036563 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1559161036563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6364854925691067512049 : Int) * (-1559161036563 : Int) * (12270605352036047362413308149760000 : Int) = (-9923833803513601161196332332047587 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9923833803513601161196332332047587) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1122692783701 : Int) * (9586410431278162001885396992 : Int) = (6841083668094024407564140625 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.hi) = N3.frac (6841083668094024407564140625) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9923833803513601161196332332047587 : Int) * 9586410431278162001885396992 + (6841083668094024407564140625 : Int) * 12270605352036047362413308149760000) * (12270605352036047362413308149760000 : Int) = (-1167246708353249919514232332047587 : Int) * 12270605352036047362413308149760000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.hi)) = N3.frac (-1167246708353249919514232332047587) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2454121070407209472482661629952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-104591525156 : Int) * 2454121070407209472482661629952000 ≤ (-233449341676315777437962893414337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1603739747526277847476105786687488 rfl
  have hInt80 : (-233449341676315777437962893414337 : Int) * 1099511627776 < ((-104591525156 : Int)+1) * 2454121070407209472482661629952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 850381322880931625006555843264511 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.lo))) = N3.frac (-104591525156) 1099511627776 := root129_rdn_cert (-104591525156 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12270605352036047362413308149760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-104591525152 : Int)-1) * 12270605352036047362413308149760000 < (-1167246708353249919514232332047587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2354912043716247518872017450303487 rfl
  have hInt84 : (-1167246708353249919514232332047587 : Int) * 1099511627776 ≤ (-104591525152 : Int) * 12270605352036047362413308149760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9915693308319799843541290699456512 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.hi))) = N3.frac (-104591525152) 1099511627776 := root129_rup_cert (-104591525152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P06.g.lo = N3.frac (-26147881289) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-104591525156 : Int) * 274877906944 = (-26147881289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.lo))) = q11EdgeS004G013082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P06.g.hi = N3.frac (-3268485161) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-104591525152 : Int) * 34359738368 = (-3268485161 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P06AtanValue.hi))) = q11EdgeS004G013082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P06.l.lo = N3.frac (639862218987) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (639862218987 : Int) * 2199023255552 = (639862218987 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.lo) = q11EdgeS004G013082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P06.l.hi = N3.frac (639862218989) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (639862218989 : Int) * 2199023255552 = (639862218989 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P06LogValue.hi) = q11EdgeS004G013082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P06.a.lo = N3.frac (1122692783699) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1122692783699 : Int) * 1099511627776 = (1122692783699 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082P06AtanValue.lo = q11EdgeS004G013082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P06.a.hi = N3.frac (1122692783701) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1122692783701 : Int) * 1099511627776 = (1122692783701 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082P06AtanValue.hi = q11EdgeS004G013082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P06_exact : edge (q11EdgeS004G013082X - pinnedEdge 6) q11EdgeS004G013082Y = q11EdgeS004G013082P06 := by
  rw [q11EdgeS004G013082P06U_exact]
  exact q11EdgeS004G013082P06AtU_exact

end Li2Lean.P0.Q11Data
end
