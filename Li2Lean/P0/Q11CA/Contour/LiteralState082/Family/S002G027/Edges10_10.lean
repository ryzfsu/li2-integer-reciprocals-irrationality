/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082F01U : Rat := ((19578090098064168921989 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082F01LogArgument : Rat := ((384196933725443478930390968380393230367716121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082F01AtanArgument : Rat := ((19578090098064168921989 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082F01U_exact : q11EdgeS002G027082X + frequencyEdge 1 = q11EdgeS002G027082F01U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 2 + (3 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (19578090098064168921989 : Int) * 5034145872028573805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G027082X + frequencyEdge 1) = N3.frac (19578090098064168921989) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082F01U = N3.frac (19578090098064168921989) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19578090098064168921989 : Int) * 5034145872028573805000 = (19578090098064168921989 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X + frequencyEdge 1) = q11EdgeS002G027082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082F01LogArgument_exact : q11EdgeS002G027082F01U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082F01LogArgument := by
  have hBridge1 : q11EdgeS002G027082F01U = N3.frac (19578090098064168921989) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19578090098064168921989 : Int) * (19578090098064168921989 : Int) * (25342624660862329788976982382332178025000000 : Int) = (383301611887918259476388468380393230367716121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082F01U * q11EdgeS002G027082F01U) = N3.frac (383301611887918259476388468380393230367716121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01U ^ 2) = (q11EdgeS002G027082F01U * q11EdgeS002G027082F01U) := pow_two q11EdgeS002G027082F01U
  have hBridge8 : (q11EdgeS002G027082F01U ^ 2) = N3.frac (383301611887918259476388468380393230367716121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383301611887918259476388468380393230367716121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (384196933725443478930390968380393230367716121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082F01U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (384196933725443478930390968380393230367716121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082F01LogArgument = N3.frac (384196933725443478930390968380393230367716121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384196933725443478930390968380393230367716121 : Int) * 25342624660862329788976982382332178025000000 = (384196933725443478930390968380393230367716121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082F01U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082F01AtanArgument_exact : q11EdgeS002G027082F01U / q11EdgeS002G027082Y = q11EdgeS002G027082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G027082F01U = N3.frac (19578090098064168921989) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19578090098064168921989 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (19578090098064168921989 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082F01U / q11EdgeS002G027082Y) = N3.frac (19578090098064168921989) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082F01AtanArgument = N3.frac (19578090098064168921989) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19578090098064168921989 : Int) * 946214477550000000000 = (19578090098064168921989 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082F01U / q11EdgeS002G027082Y) = q11EdgeS002G027082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082F01LogK : Int := 4
def q11EdgeS002G027082F01LogDown : Rat := ((1041794707631 : Rat) / 1099511627776)
def q11EdgeS002G027082F01LogUp : Rat := ((65112169227 : Rat) / 68719476736)
def q11EdgeS002G027082F01LogY : Rat := ((-57716920145 : Rat) / 2141306335407)
theorem q11EdgeS002G027082F01LogK_exact : logRed q11EdgeS002G027082F01LogArgument = q11EdgeS002G027082F01LogK := by
  have hBridge1 : q11EdgeS002G027082F01LogArgument = N3.frac (384196933725443478930390968380393230367716121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2552415356669355918354888932839319567370281 : Int) * 384196933725443478930390968380393230367716121 + (-38694893159212853049548660429258148333533596 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082F01LogArgument.num = (384196933725443478930390968380393230367716121 : Int) ∧ q11EdgeS002G027082F01LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (2552415356669355918354888932839319567370281) (-38694893159212853049548660429258148333533596) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384196933725443478930390968380393230367716121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384196933725443478930390968380393230367716121 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384196933725443478930390968380393230367716121 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405481994573797276623631718117314848400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384196933725443478930390968380393230367716121 : Int) * 1 * (405481994573797276623631718117314848400000000 : Int) = (384196933725443478930390968380393230367716121 : Int) * 25342624660862329788976982382332178025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082F01LogArgument / pow2z (4 : Int)) = N3.frac (384196933725443478930390968380393230367716121) (405481994573797276623631718117314848400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (405481994573797276623631718117314848400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405481994573797276623631718117314848399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384196933725443478930390968380393230367716121 : Int) * 3 ≤ (4 : Int) * 405481994573797276623631718117314848400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469337177118858669703353967328079702496851637 rfl
  have hBridge42 : (q11EdgeS002G027082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (405481994573797276623631718117314848400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405481994573797276623631718117314848399999999 rfl
  have hInt45 : (2 : Int) * 405481994573797276623631718117314848400000000 ≤ (384196933725443478930390968380393230367716121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341626812028735883543909468906549994303148363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G027082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384196933725443478930390968380393230367716121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G027082F01LogDown_exact : rdn (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK) = q11EdgeS002G027082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogArgument = N3.frac (384196933725443478930390968380393230367716121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405481994573797276623631718117314848400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384196933725443478930390968380393230367716121 : Int) * 1 * (405481994573797276623631718117314848400000000 : Int) = (384196933725443478930390968380393230367716121 : Int) * 25342624660862329788976982382332178025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK) = N3.frac (384196933725443478930390968380393230367716121) (405481994573797276623631718117314848400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405481994573797276623631718117314848400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041794707631 : Int) * 405481994573797276623631718117314848400000000 ≤ (384196933725443478930390968380393230367716121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366489132658096438568878836925419099786576896 rfl
  have hInt18 : (384196933725443478930390968380393230367716121 : Int) * 1099511627776 < ((1041794707631 : Int)+1) * 405481994573797276623631718117314848400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38992861915700838054752881191895748613423103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK)) = N3.frac (1041794707631) 1099511627776 := root129_rdn_cert (1041794707631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F01LogDown = N3.frac (1041794707631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041794707631 : Int) * 1099511627776 = (1041794707631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK)) = q11EdgeS002G027082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F01LogUp_exact : rup (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK) = q11EdgeS002G027082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogArgument = N3.frac (384196933725443478930390968380393230367716121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405481994573797276623631718117314848400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384196933725443478930390968380393230367716121 : Int) * 1 * (405481994573797276623631718117314848400000000 : Int) = (384196933725443478930390968380393230367716121 : Int) * 25342624660862329788976982382332178025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK) = N3.frac (384196933725443478930390968380393230367716121) (405481994573797276623631718117314848400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405481994573797276623631718117314848400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041794707632 : Int)-1) * 405481994573797276623631718117314848400000000 < (384196933725443478930390968380393230367716121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366489132658096438568878836925419099786576895 rfl
  have hInt18 : (384196933725443478930390968380393230367716121 : Int) * 1099511627776 ≤ (1041794707632 : Int) * 405481994573797276623631718117314848400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38992861915700838054752881191895748613423104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK)) = N3.frac (1041794707632) 1099511627776 := root129_rup_cert (1041794707632 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F01LogUp = N3.frac (65112169227) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041794707632 : Int) * 68719476736 = (65112169227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082F01LogArgument / pow2z q11EdgeS002G027082F01LogK)) = q11EdgeS002G027082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F01LogY_exact : logCoordinate q11EdgeS002G027082F01LogDown = q11EdgeS002G027082F01LogY := by
  have hBridge1 : q11EdgeS002G027082F01LogDown = N3.frac (1041794707631) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041794707631 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-57716920145 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082F01LogDown - (1 : Rat)) = N3.frac (-57716920145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041794707631 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2141306335407 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082F01LogDown + (1 : Rat)) = N3.frac (2141306335407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57716920145 : Int) * 1099511627776 * (2141306335407 : Int) = (-57716920145 : Int) * 1099511627776 * (2141306335407 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082F01LogDown - (1 : Rat)) / (q11EdgeS002G027082F01LogDown + (1 : Rat))) = N3.frac (-57716920145) (2141306335407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082F01LogDown = ((q11EdgeS002G027082F01LogDown - (1 : Rat)) / (q11EdgeS002G027082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082F01LogDown = N3.frac (-57716920145) (2141306335407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt23 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57716920145 : Int) * 2141306335407 = (-57716920145 : Int) * 2141306335407 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082F01LogDown = q11EdgeS002G027082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082F01LogH0 : Rat := ((52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716 : Rat) / 52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391)
def q11EdgeS002G027082F01LogH1 : Rat := ((3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933 : Rat) / 11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959)
def q11EdgeS002G027082F01LogH2 : Rat := ((2475527331229791142539648620692622216092098463990716444361141637949392758816 : Rat) / 12371213057054784139166372141583424371987129499795849906586797373207896970955)
def q11EdgeS002G027082F01LogH3 : Rat := ((77131561316589491687811951507998279677324647779837 : Rat) / 539615825862368415529457377955026384079114345754159)
def q11EdgeS002G027082F01LogH4 : Rat := ((1869151934386478894881532 : Rat) / 16812373680865237133470713)
def q11EdgeS002G027082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F01LogP1 : Rat := ((3331242871024306821025 : Rat) / 4585192822054155581855649)
def q11EdgeS002G027082F01LogP2 : Rat := ((11097179065750266489512999147098341382050625 : Rat) / 21023993215416951254394443296949079899186273211201)
def q11EdgeS002G027082F01LogP3 : Rat := ((36967398651260752654973943105507077574559928924392230689364390625 : Rat) / 96399062782245071214283419285065644457042567530876752518858161349671924449)
def q11EdgeS002G027082F01LogP4 : Rat := ((123147383217325957386752292166371298221400827418123935777234464499057376988930062890625 : Rat) / 442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401)
def q11EdgeS002G027082F01LogP5 : Rat := ((410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625 : Rat) / 2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249)
def q11EdgeS002G027082F01LogP6 : Rat := ((1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625 : Rat) / 9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601)
theorem q11EdgeS002G027082F01LogH6_exact : hsum (q11EdgeS002G027082F01LogY ^ 2) 6 0 = q11EdgeS002G027082F01LogH6 := by
  have hBridge1 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt2 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge6 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge8 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082F01LogH5_exact : hsum (q11EdgeS002G027082F01LogY ^ 2) 5 1 = q11EdgeS002G027082F01LogH5 := by
  have hBridge1 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt2 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge6 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge8 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3331242871024306821025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4585192822054155581855649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH6)) = q11EdgeS002G027082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 5 0 q11EdgeS002G027082F01LogH6 q11EdgeS002G027082F01LogH5 q11EdgeS002G027082F01LogH6_exact hBridge32
theorem q11EdgeS002G027082F01LogH4_exact : hsum (q11EdgeS002G027082F01LogY ^ 2) 4 2 = q11EdgeS002G027082F01LogH4 := by
  have hBridge1 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt2 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge6 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge8 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogH4 = N3.frac (1869151934386478894881532) (16812373680865237133470713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50437121042595711400412139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3331242871024306821025 : Int) * (1 : Int) * (50437121042595711400412139 : Int) = (3331242871024306821025 : Int) * 4585192822054155581855649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH5) = N3.frac (3331242871024306821025) (50437121042595711400412139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50437121042595711400412139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16812373680865237133470713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50437121042595711400412139 + (3331242871024306821025 : Int) * 9) * (16812373680865237133470713 : Int) = (1869151934386478894881532 : Int) * 9 * 50437121042595711400412139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH5)) = N3.frac (1869151934386478894881532) (16812373680865237133470713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16812373680865237133470713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16812373680865237133470713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1869151934386478894881532 : Int) * 16812373680865237133470713 = (1869151934386478894881532 : Int) * 16812373680865237133470713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH5)) = q11EdgeS002G027082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 4 1 q11EdgeS002G027082F01LogH5 q11EdgeS002G027082F01LogH4 q11EdgeS002G027082F01LogH5_exact hBridge32
theorem q11EdgeS002G027082F01LogH3_exact : hsum (q11EdgeS002G027082F01LogY ^ 2) 3 3 = q11EdgeS002G027082F01LogH3 := by
  have hBridge1 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt2 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge6 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge8 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogH3 = N3.frac (77131561316589491687811951507998279677324647779837) (539615825862368415529457377955026384079114345754159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F01LogH4 = N3.frac (1869151934386478894881532) (16812373680865237133470713) := rfl
  have hInt19 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16812373680865237133470713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77087975123195487932779625422146626297016335107737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3331242871024306821025 : Int) * (1869151934386478894881532 : Int) * (77087975123195487932779625422146626297016335107737 : Int) = (6226599056286250718903726550236197186901810300 : Int) * 4585192822054155581855649 * 16812373680865237133470713 := rfl
  have hBridge23 : ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH4) = N3.frac (6226599056286250718903726550236197186901810300) (77087975123195487932779625422146626297016335107737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77087975123195487932779625422146626297016335107737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539615825862368415529457377955026384079114345754159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77087975123195487932779625422146626297016335107737 + (6226599056286250718903726550236197186901810300 : Int) * 7) * (539615825862368415529457377955026384079114345754159 : Int) = (77131561316589491687811951507998279677324647779837 : Int) * 7 * 77087975123195487932779625422146626297016335107737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH4)) = N3.frac (77131561316589491687811951507998279677324647779837) (539615825862368415529457377955026384079114345754159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539615825862368415529457377955026384079114345754159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539615825862368415529457377955026384079114345754159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77131561316589491687811951507998279677324647779837 : Int) * 539615825862368415529457377955026384079114345754159 = (77131561316589491687811951507998279677324647779837 : Int) * 539615825862368415529457377955026384079114345754159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH4)) = q11EdgeS002G027082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 3 2 q11EdgeS002G027082F01LogH4 q11EdgeS002G027082F01LogH3 q11EdgeS002G027082F01LogH4_exact hBridge32
theorem q11EdgeS002G027082F01LogH2_exact : hsum (q11EdgeS002G027082F01LogY ^ 2) 2 4 = q11EdgeS002G027082F01LogH2 := by
  have hBridge1 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt2 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge6 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge8 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogH2 = N3.frac (2475527331229791142539648620692622216092098463990716444361141637949392758816) (12371213057054784139166372141583424371987129499795849906586797373207896970955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F01LogH3 = N3.frac (77131561316589491687811951507998279677324647779837) (539615825862368415529457377955026384079114345754159) := rfl
  have hInt19 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539615825862368415529457377955026384079114345754159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2474242611410956827833274428316684874397425899959169981317359474641579394191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3331242871024306821025 : Int) * (77131561316589491687811951507998279677324647779837 : Int) * (2474242611410956827833274428316684874397425899959169981317359474641579394191 : Int) = (256943963766862941274838475187468338934512806309292608756432661562672925 : Int) * 4585192822054155581855649 * 539615825862368415529457377955026384079114345754159 := rfl
  have hBridge23 : ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH3) = N3.frac (256943963766862941274838475187468338934512806309292608756432661562672925) (2474242611410956827833274428316684874397425899959169981317359474641579394191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2474242611410956827833274428316684874397425899959169981317359474641579394191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12371213057054784139166372141583424371987129499795849906586797373207896970955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2474242611410956827833274428316684874397425899959169981317359474641579394191 + (256943963766862941274838475187468338934512806309292608756432661562672925 : Int) * 5) * (12371213057054784139166372141583424371987129499795849906586797373207896970955 : Int) = (2475527331229791142539648620692622216092098463990716444361141637949392758816 : Int) * 5 * 2474242611410956827833274428316684874397425899959169981317359474641579394191 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH3)) = N3.frac (2475527331229791142539648620692622216092098463990716444361141637949392758816) (12371213057054784139166372141583424371987129499795849906586797373207896970955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12371213057054784139166372141583424371987129499795849906586797373207896970955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12371213057054784139166372141583424371987129499795849906586797373207896970955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2475527331229791142539648620692622216092098463990716444361141637949392758816 : Int) * 12371213057054784139166372141583424371987129499795849906586797373207896970955 = (2475527331229791142539648620692622216092098463990716444361141637949392758816 : Int) * 12371213057054784139166372141583424371987129499795849906586797373207896970955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH3)) = q11EdgeS002G027082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 2 3 q11EdgeS002G027082F01LogH3 q11EdgeS002G027082F01LogH2 q11EdgeS002G027082F01LogH3_exact hBridge32
theorem q11EdgeS002G027082F01LogH1_exact : hsum (q11EdgeS002G027082F01LogY ^ 2) 1 5 = q11EdgeS002G027082F01LogH1 := by
  have hBridge1 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt2 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge6 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge8 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogH1 = N3.frac (3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933) (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F01LogH2 = N3.frac (2475527331229791142539648620692622216092098463990716444361141637949392758816) (12371213057054784139166372141583424371987129499795849906586797373207896970955) := rfl
  have hInt19 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12371213057054784139166372141583424371987129499795849906586797373207896970955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3331242871024306821025 : Int) * (2475527331229791142539648620692622216092098463990716444361141637949392758816 : Int) * (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) = (1649316554837013921237369545795424468528517633468722775548284196542957665368626727706394300581280 : Int) * 4585192822054155581855649 * 12371213057054784139166372141583424371987129499795849906586797373207896970955 := rfl
  have hBridge23 : ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH2) = N3.frac (1649316554837013921237369545795424468528517633468722775548284196542957665368626727706394300581280) (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 + (1649316554837013921237369545795424468528517633468722775548284196542957665368626727706394300581280 : Int) * 3) * (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) = (3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933 : Int) * 3 * 11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH2)) = N3.frac (3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933) (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933 : Int) * 11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 = (3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933 : Int) * 11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH2)) = q11EdgeS002G027082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 1 4 q11EdgeS002G027082F01LogH2 q11EdgeS002G027082F01LogH1 q11EdgeS002G027082F01LogH2_exact hBridge32
theorem q11EdgeS002G027082F01LogH0_exact : hsum (q11EdgeS002G027082F01LogY ^ 2) 0 6 = q11EdgeS002G027082F01LogH0 := by
  have hBridge1 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt2 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge6 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge8 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F01LogH0 = N3.frac (52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716) (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F01LogH1 = N3.frac (3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933) (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959) := rfl
  have hInt19 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3331242871024306821025 : Int) * (3783275803842186543056577547699868349635093572450576726783631806733351439021024797717584526644292933 : Int) * (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) = (12603010550668037738461563541080588574261415015034548064461172254825286841402145039837630776693918541476382815160103316325 : Int) * 4585192822054155581855649 * 11344879461862048587406020534462218775499695164451324012024250567610425444066968512969634397031134959 := rfl
  have hBridge23 : ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH1) = N3.frac (12603010550668037738461563541080588574261415015034548064461172254825286841402145039837630776693918541476382815160103316325) (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 + (12603010550668037738461563541080588574261415015034548064461172254825286841402145039837630776693918541476382815160103316325 : Int) * 1) * (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) = (52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716 : Int) * 1 * 52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH1)) = N3.frac (52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716) (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716 : Int) * 52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 = (52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716 : Int) * 52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F01LogY ^ 2) * q11EdgeS002G027082F01LogH1)) = q11EdgeS002G027082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 0 5 q11EdgeS002G027082F01LogH1 q11EdgeS002G027082F01LogH0 q11EdgeS002G027082F01LogH1_exact hBridge32
theorem q11EdgeS002G027082F01LogP0_exact : (q11EdgeS002G027082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F01LogP0 := by
  have hBridge1 : q11EdgeS002G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082F01LogP1_exact : (q11EdgeS002G027082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F01LogP1 := by
  have hBridge1 : q11EdgeS002G027082F01LogP1 = N3.frac (3331242871024306821025) (4585192822054155581855649) := rfl
  have hBridge2 : q11EdgeS002G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt4 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge8 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge10 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3331242871024306821025 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 1 * 4585192822054155581855649 := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogP0 * (q11EdgeS002G027082F01LogY ^ 2)) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3331242871024306821025 : Int) * 4585192822054155581855649 = (3331242871024306821025 : Int) * 4585192822054155581855649 := rfl
  have hBridge19 : (q11EdgeS002G027082F01LogP0 * (q11EdgeS002G027082F01LogY ^ 2)) = q11EdgeS002G027082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 0 q11EdgeS002G027082F01LogP0 q11EdgeS002G027082F01LogP1 q11EdgeS002G027082F01LogP0_exact hBridge19
theorem q11EdgeS002G027082F01LogP2_exact : (q11EdgeS002G027082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F01LogP2 := by
  have hBridge1 : q11EdgeS002G027082F01LogP2 = N3.frac (11097179065750266489512999147098341382050625) (21023993215416951254394443296949079899186273211201) := rfl
  have hBridge2 : q11EdgeS002G027082F01LogP1 = N3.frac (3331242871024306821025) (4585192822054155581855649) := rfl
  have hBridge3 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt4 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge8 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge10 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge9.trans hBridge8
  have hInt11 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21023993215416951254394443296949079899186273211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3331242871024306821025 : Int) * (3331242871024306821025 : Int) * (21023993215416951254394443296949079899186273211201 : Int) = (11097179065750266489512999147098341382050625 : Int) * 4585192822054155581855649 * 4585192822054155581855649 := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogP1 * (q11EdgeS002G027082F01LogY ^ 2)) = N3.frac (11097179065750266489512999147098341382050625) (21023993215416951254394443296949079899186273211201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21023993215416951254394443296949079899186273211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21023993215416951254394443296949079899186273211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11097179065750266489512999147098341382050625 : Int) * 21023993215416951254394443296949079899186273211201 = (11097179065750266489512999147098341382050625 : Int) * 21023993215416951254394443296949079899186273211201 := rfl
  have hBridge19 : (q11EdgeS002G027082F01LogP1 * (q11EdgeS002G027082F01LogY ^ 2)) = q11EdgeS002G027082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 1 q11EdgeS002G027082F01LogP1 q11EdgeS002G027082F01LogP2 q11EdgeS002G027082F01LogP1_exact hBridge19
theorem q11EdgeS002G027082F01LogP3_exact : (q11EdgeS002G027082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F01LogP3 := by
  have hBridge1 : q11EdgeS002G027082F01LogP3 = N3.frac (36967398651260752654973943105507077574559928924392230689364390625) (96399062782245071214283419285065644457042567530876752518858161349671924449) := rfl
  have hBridge2 : q11EdgeS002G027082F01LogP2 = N3.frac (11097179065750266489512999147098341382050625) (21023993215416951254394443296949079899186273211201) := rfl
  have hBridge3 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt4 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge8 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge10 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge9.trans hBridge8
  have hInt11 : (21023993215416951254394443296949079899186273211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96399062782245071214283419285065644457042567530876752518858161349671924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11097179065750266489512999147098341382050625 : Int) * (3331242871024306821025 : Int) * (96399062782245071214283419285065644457042567530876752518858161349671924449 : Int) = (36967398651260752654973943105507077574559928924392230689364390625 : Int) * 21023993215416951254394443296949079899186273211201 * 4585192822054155581855649 := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogP2 * (q11EdgeS002G027082F01LogY ^ 2)) = N3.frac (36967398651260752654973943105507077574559928924392230689364390625) (96399062782245071214283419285065644457042567530876752518858161349671924449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96399062782245071214283419285065644457042567530876752518858161349671924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96399062782245071214283419285065644457042567530876752518858161349671924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36967398651260752654973943105507077574559928924392230689364390625 : Int) * 96399062782245071214283419285065644457042567530876752518858161349671924449 = (36967398651260752654973943105507077574559928924392230689364390625 : Int) * 96399062782245071214283419285065644457042567530876752518858161349671924449 := rfl
  have hBridge19 : (q11EdgeS002G027082F01LogP2 * (q11EdgeS002G027082F01LogY ^ 2)) = q11EdgeS002G027082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 2 q11EdgeS002G027082F01LogP2 q11EdgeS002G027082F01LogP3 q11EdgeS002G027082F01LogP2_exact hBridge19
theorem q11EdgeS002G027082F01LogP4_exact : (q11EdgeS002G027082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F01LogP4 := by
  have hBridge1 : q11EdgeS002G027082F01LogP4 = N3.frac (123147383217325957386752292166371298221400827418123935777234464499057376988930062890625) (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401) := rfl
  have hBridge2 : q11EdgeS002G027082F01LogP3 = N3.frac (36967398651260752654973943105507077574559928924392230689364390625) (96399062782245071214283419285065644457042567530876752518858161349671924449) := rfl
  have hBridge3 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt4 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge8 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge10 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge9.trans hBridge8
  have hInt11 : (96399062782245071214283419285065644457042567530876752518858161349671924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36967398651260752654973943105507077574559928924392230689364390625 : Int) * (3331242871024306821025 : Int) * (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 : Int) = (123147383217325957386752292166371298221400827418123935777234464499057376988930062890625 : Int) * 96399062782245071214283419285065644457042567530876752518858161349671924449 * 4585192822054155581855649 := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogP3 * (q11EdgeS002G027082F01LogY ^ 2)) = N3.frac (123147383217325957386752292166371298221400827418123935777234464499057376988930062890625) (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123147383217325957386752292166371298221400827418123935777234464499057376988930062890625 : Int) * 442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 = (123147383217325957386752292166371298221400827418123935777234464499057376988930062890625 : Int) * 442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 := rfl
  have hBridge19 : (q11EdgeS002G027082F01LogP3 * (q11EdgeS002G027082F01LogY ^ 2)) = q11EdgeS002G027082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 3 q11EdgeS002G027082F01LogP3 q11EdgeS002G027082F01LogP4 q11EdgeS002G027082F01LogP3_exact hBridge19
theorem q11EdgeS002G027082F01LogP5_exact : (q11EdgeS002G027082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F01LogP5 := by
  have hBridge1 : q11EdgeS002G027082F01LogP5 = N3.frac (410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625) (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249) := rfl
  have hBridge2 : q11EdgeS002G027082F01LogP4 = N3.frac (123147383217325957386752292166371298221400827418123935777234464499057376988930062890625) (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401) := rfl
  have hBridge3 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt4 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge8 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge10 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge9.trans hBridge8
  have hInt11 : (442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123147383217325957386752292166371298221400827418123935777234464499057376988930062890625 : Int) * (3331242871024306821025 : Int) * (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 : Int) = (410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625 : Int) * 442008290721897996911922877966060471772715396017584052416529242893912679638972799206609132351862401 * 4585192822054155581855649 := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogP4 * (q11EdgeS002G027082F01LogY ^ 2)) = N3.frac (410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625) (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625 : Int) * 2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 = (410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625 : Int) * 2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 := rfl
  have hBridge19 : (q11EdgeS002G027082F01LogP4 * (q11EdgeS002G027082F01LogY ^ 2)) = q11EdgeS002G027082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 4 q11EdgeS002G027082F01LogP4 q11EdgeS002G027082F01LogP5 q11EdgeS002G027082F01LogP4_exact hBridge19
theorem q11EdgeS002G027082F01LogP6_exact : (q11EdgeS002G027082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F01LogP6 := by
  have hBridge1 : q11EdgeS002G027082F01LogP6 = N3.frac (1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625) (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601) := rfl
  have hBridge2 : q11EdgeS002G027082F01LogP5 = N3.frac (410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625) (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249) := rfl
  have hBridge3 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hInt4 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge8 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge10 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge9.trans hBridge8
  have hInt11 : (2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (410233842428015460631428993847420097810752982639691187989213405306193305712373021865652060429299416025390625 : Int) * (3331242871024306821025 : Int) * (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 : Int) = (1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625 : Int) * 2026693241906473109825792193660965123233322251007480961752771145132264298193964423057440421224045152667642524245948692553249 * 4585192822054155581855649 := rfl
  have hBridge15 : (q11EdgeS002G027082F01LogP5 * (q11EdgeS002G027082F01LogY ^ 2)) = N3.frac (1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625) (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625 : Int) * 9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 = (1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625 : Int) * 9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 := rfl
  have hBridge19 : (q11EdgeS002G027082F01LogP5 * (q11EdgeS002G027082F01LogY ^ 2)) = q11EdgeS002G027082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01LogY ^ 2) 5 q11EdgeS002G027082F01LogP5 q11EdgeS002G027082F01LogP6 q11EdgeS002G027082F01LogP5_exact hBridge19
def q11EdgeS002G027082F01LogPositive : QI := ⟨((747301638141 : Rat) / 274877906944), ((1494603276283 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082F01LogPositive_exact : logPos q11EdgeS002G027082F01LogArgument q11EdgeS002G027082F01LogK = q11EdgeS002G027082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082F01LogArgument q11EdgeS002G027082F01LogK q11EdgeS002G027082F01LogDown q11EdgeS002G027082F01LogUp q11EdgeS002G027082F01LogY q11EdgeS002G027082F01LogH0 q11EdgeS002G027082F01LogP6 q11EdgeS002G027082F01LogPositive
    q11EdgeS002G027082F01LogDown_exact q11EdgeS002G027082F01LogUp_exact q11EdgeS002G027082F01LogY_exact q11EdgeS002G027082F01LogH0_exact q11EdgeS002G027082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F01LogDown = N3.frac (1041794707631) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082F01LogUp = N3.frac (65112169227) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G027082F01LogY = N3.frac (-57716920145) (2141306335407) := rfl
  have hBridge7 : q11EdgeS002G027082F01LogH0 = N3.frac (52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716) (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391) := rfl
  have hBridge8 : q11EdgeS002G027082F01LogP6 = N3.frac (1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625) (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041794707631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041794707630 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2141306335407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141306335406 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57716920145 : Int) * 1 < (0 : Int) * 2141306335407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57716920144 rfl
  have hBridge16 : q11EdgeS002G027082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082F01LogY) = N3.frac (57716920145) (2141306335407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57716920145) (2141306335407))
  have hInt18 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57716920145 : Int) * (52031062886150144523267127867505852084896199190873712566385587230649608940486489003514141775527186170344301171794509878849716 : Int) * (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 : Int) = (-3003072701659401117929617913632339405104135689313671680973759949470335175693536743267246345236311119470310397888293653026982682827928820 : Int) * 2141306335407 * 52018459875599476485528666303964771496321937775858678018321126058394783653645086858474304144750492251802824788979349775533391 := rfl
  have hBridge22 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0) = N3.frac (-3003072701659401117929617913632339405104135689313671680973759949470335175693536743267246345236311119470310397888293653026982682827928820) (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3003072701659401117929617913632339405104135689313671680973759949470335175693536743267246345236311119470310397888293653026982682827928820 : Int) * (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 : Int) = (-6006145403318802235859235827264678810208271378627343361947519898940670351387073486534492690472622238940620795776587306053965365655857640 : Int) * 1 * 111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) = N3.frac (-6006145403318802235859235827264678810208271378627343361947519898940670351387073486534492690472622238940620795776587306053965365655857640) (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19898687199967729476995258547391435566829439204858228351936319357398084318334919303569577792001439102652359841443802001455627950966927245540592351957403091450607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57716920145 : Int) * (1366588563041235314492524817544422140617638647035931998700095887091613461675574631588684307242091695386823140092950561777587890625 : Int) * (19898687199967729476995258547391435566829439204858228351936319357398084318334919303569577792001439102652359841443802001455627950966927245540592351957403091450607 : Int) = (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625 : Int) * 2141306335407 * 9292779305295226850267596681505415579624077964515632285923469710851638677853303208801875321598521234824517389227367799311203764148611325867163953601 := rfl
  have hBridge32 : ((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) = N3.frac (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625) (19898687199967729476995258547391435566829439204858228351936319357398084318334919303569577792001439102652359841443802001455627950966927245540592351957403091450607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2141306335407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57716920145 : Int) * (-57716920145 : Int) * (4585192822054155581855649 : Int) = (3331242871024306821025 : Int) * 2141306335407 * 2141306335407 := rfl
  have hBridge37 : (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) = N3.frac (3331242871024306821025) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082F01LogY ^ 2) = (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogY) := pow_two q11EdgeS002G027082F01LogY
  have hBridge39 : (q11EdgeS002G027082F01LogY ^ 2) = N3.frac (3331242871024306821025) (4585192822054155581855649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4585192822054155581855649 - (3331242871024306821025 : Int) * 1) * (4585192822054155581855649 : Int) = (4581861579183131275034624 : Int) * 1 * 4585192822054155581855649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2)) = N3.frac (4581861579183131275034624) (4585192822054155581855649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19898687199967729476995258547391435566829439204858228351936319357398084318334919303569577792001439102652359841443802001455627950966927245540592351957403091450607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4585192822054155581855649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19884230368499529947052186136822690889276364952696544143641760397376718618055197522815612734161200875815562671206661553059907777820930354842748047533580885164032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4581861579183131275034624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625 : Int) * 4585192822054155581855649 * (19884230368499529947052186136822690889276364952696544143641760397376718618055197522815612734161200875815562671206661553059907777820930354842748047533580885164032 : Int) = (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625 : Int) * 19898687199967729476995258547391435566829439204858228351936319357398084318334919303569577792001439102652359841443802001455627950966927245540592351957403091450607 * (4581861579183131275034624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))) = N3.frac (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625) (19884230368499529947052186136822690889276364952696544143641760397376718618055197522815612734161200875815562671206661553059907777820930354842748047533580885164032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19884230368499529947052186136822690889276364952696544143641760397376718618055197522815612734161200875815562671206661553059907777820930354842748047533580885164032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625 : Int) * (9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 : Int) = (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625 : Int) * 1 * 19884230368499529947052186136822690889276364952696544143641760397376718618055197522815612734161200875815562671206661553059907777820930354842748047533580885164032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2)))) = N3.frac (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625) (9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G027082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G027082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G027082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((65112169227 : Int) * 1099511627776 - (1041794707631 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G027082F01LogUp - q11EdgeS002G027082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041794707631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041794707631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041794707631 : Int) = (1 : Int) * 1099511627776 * (1041794707631 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082F01LogUp - q11EdgeS002G027082F01LogDown) / q11EdgeS002G027082F01LogDown) = N3.frac (1) (1041794707631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6006145403318802235859235827264678810208271378627343361947519898940670351387073486534492690472622238940620795776587306053965365655857640 : Int) * 9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 - (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625 : Int) * 111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137) * (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) = (-41278990293680688183877167217159201263815007527210625743155336780112855898230735822652089175569229533343960308850334950592896745424749177938581290590242296219165 : Int) * 111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 * 9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) = N3.frac (-41278990293680688183877167217159201263815007527210625743155336780112855898230735822652089175569229533343960308850334950592896745424749177938581290590242296219165) (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41278990293680688183877167217159201263815007527210625743155336780112855898230735822652089175569229533343960308850334950592896745424749177938581290590242296219165 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232) * (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 : Int) = (992420451739274315370286862464552400403507648622281720548229651946537208561406589432014535504790101875058991393566066226715779163540161339150956055638296309867252523099574579263 : Int) * 765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) + ((q11EdgeS002G027082F01LogK : Rat) * L2.lo)) = N3.frac (992420451739274315370286862464552400403507648622281720548229651946537208561406589432014535504790101875058991393566066226715779163540161339150956055638296309867252523099574579263) (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6006145403318802235859235827264678810208271378627343361947519898940670351387073486534492690472622238940620795776587306053965365655857640 : Int) * 9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 + (78875282964121276988719016093642107680198210769438728114623678119109590466736158908391886646706451565408936061982975451549929533922119140625 : Int) * 111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137) * (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) = (-41278990293680688171730373640684524607552279048789741160404812321619291768578689392309212243691861061451609765257541409519920591879370958399892142366235948562915 : Int) * 111387457689735984090515055910390968007615256557925025980130755246631028474271347278709826251270027840067254238020269547645073510974075137 * 9942115184249764973526093068411345444638182476348272071820880198688359309027598761407806367080600437907781335603330776529953888910465177421374023766790442582016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) = N3.frac (-41278990293680688171730373640684524607552279048789741160404812321619291768578689392309212243691861061451609765257541409519920591879370958399892142366235948562915) (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041794707631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41278990293680688171730373640684524607552279048789741160404812321619291768578689392309212243691861061451609765257541409519920591879370958399892142366235948562915 : Int) * 1041794707631 + (1 : Int) * 765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232) * (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) = (-41278990292945857342220741999274263919274661311830012818593196296729007829371428185562321675000276087387409499471022304916557585171289850618542433846921947331043 : Int) * 765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 * 1041794707631 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) + ((q11EdgeS002G027082F01LogUp - q11EdgeS002G027082F01LogDown) / q11EdgeS002G027082F01LogDown)) = N3.frac (-41278990292945857342220741999274263919274661311830012818593196296729007829371428185562321675000276087387409499471022304916557585171289850618542433846921947331043) (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41278990292945857342220741999274263919274661311830012818593196296729007829371428185562321675000276087387409499471022304916557585171289850618542433846921947331043 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232) * (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 : Int) = (992420451739624710022042479937503271373464229204161959711395078527967222154593987740904774346681130214669165177078247308750813253400736636740861152897695544416729718515153162177 : Int) * 765542869187231902961509166267673599237140050678816949530207775299003666795125104628401090265206233718899162841456469792806449446105818661445799830042864078815232 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) + ((q11EdgeS002G027082F01LogUp - q11EdgeS002G027082F01LogDown) / q11EdgeS002G027082F01LogDown)) + ((q11EdgeS002G027082F01LogK : Rat) * L2.hi)) = N3.frac (992420451739624710022042479937503271373464229204161959711395078527967222154593987740904774346681130214669165177078247308750813253400736636740861152897695544416729718515153162177) (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989206552564 : Int) * 365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 ≤ (992420451739274315370286862464552400403507648622281720548229651946537208561406589432014535504790101875058991393566066226715779163540161339150956055638296309867252523099574579263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278054194477945955431522076739502814555201207993775848662452661077255141032496900346306543880681494309283696413106138238167776636183278055436064482436245526056286578571464409088 rfl
  have hInt115 : (992420451739274315370286862464552400403507648622281720548229651946537208561406589432014535504790101875058991393566066226715779163540161339150956055638296309867252523099574579263 : Int) * 1099511627776 < ((2989206552564 : Int)+1) * 365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86985091747960370367232217783580681174788821664931269147895742519147822031279642616912664963124883921239967508944561850717744988432304726091359295164454889943713421428535590911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) + ((q11EdgeS002G027082F01LogK : Rat) * L2.lo))) = N3.frac (2989206552564) 1099511627776 := root129_rdn_cert (2989206552564 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989206552566 : Int)-1) * 365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 < (992420451739624710022042479937503271373464229204161959711395078527967222154593987740904774346681130214669165177078247308750813253400736636740861152897695544416729718515153162177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298277902167863253468967572470323226451266191315270972165637517148135156787096518548113002732203830078478884323468760951534057352459858466950289600179634251230339067186985828351 rfl
  have hInt119 : (992420451739624710022042479937503271373464229204161959711395078527967222154593987740904774346681130214669165177078247308750813253400736636740861152897695544416729718515153162177 : Int) * 1099511627776 ≤ (2989206552566 : Int) * 365039286225906325798754294523083495729990029658707117810348403596402963063776542963219208843806378230523663922050700088885521624615582781527423777600700416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66761384058043072329786722052760269278723838343436145644710886448267806276680024415106206111602548152044779598581939137351464272155724314577134177421066164769660932813014171648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) + ((q11EdgeS002G027082F01LogUp - q11EdgeS002G027082F01LogDown) / q11EdgeS002G027082F01LogDown)) + ((q11EdgeS002G027082F01LogK : Rat) * L2.hi))) = N3.frac (2989206552566) 1099511627776 := root129_rup_cert (2989206552566 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082F01LogPositive.lo = N3.frac (747301638141) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G027082F01LogPositive.hi = N3.frac (1494603276283) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989206552564 : Int) * 274877906944 = (747301638141 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) + ((q11EdgeS002G027082F01LogK : Rat) * L2.lo))) = q11EdgeS002G027082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989206552566 : Int) * 549755813888 = (1494603276283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082F01LogY * q11EdgeS002G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F01LogY) * q11EdgeS002G027082F01LogP6) / ((1 : Rat) - (q11EdgeS002G027082F01LogY ^ 2))))) + ((q11EdgeS002G027082F01LogUp - q11EdgeS002G027082F01LogDown) / q11EdgeS002G027082F01LogDown)) + ((q11EdgeS002G027082F01LogK : Rat) * L2.hi))) = q11EdgeS002G027082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082F01LogValue : QI := ⟨((747301638141 : Rat) / 274877906944), ((1494603276283 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082F01LogValue_exact : logI q11EdgeS002G027082F01LogArgument = q11EdgeS002G027082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082F01LogArgument q11EdgeS002G027082F01LogK q11EdgeS002G027082F01LogPositive q11EdgeS002G027082F01LogValue q11EdgeS002G027082F01LogK_exact q11EdgeS002G027082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F01LogArgument = N3.frac (384196933725443478930390968380393230367716121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (384196933725443478930390968380393230367716121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384196933725443478930390968380393230367716120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F01LogPositive.lo = N3.frac (747301638141) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G027082F01LogPositive.hi = N3.frac (1494603276283) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G027082F01LogValue.lo = N3.frac (747301638141) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G027082F01LogValue.hi = N3.frac (1494603276283) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747301638141 : Int) * 274877906944 = (747301638141 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G027082F01LogPositive.lo = q11EdgeS002G027082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1494603276283 : Int) * 549755813888 = (1494603276283 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G027082F01LogPositive.hi = q11EdgeS002G027082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082F01AtanMagnitude : Rat := ((19578090098064168921989 : Rat) / 946214477550000000000)
def q11EdgeS002G027082F01AtanReduced : Rat := ((946214477550000000000 : Rat) / 19578090098064168921989)
def q11EdgeS002G027082F01AtanRatio : Rat := ((946214477550000000000 : Rat) / 19578090098064168921989)
def q11EdgeS002G027082F01AtanDown : Rat := ((53139699287 : Rat) / 1099511627776)
def q11EdgeS002G027082F01AtanUp : Rat := ((6642462411 : Rat) / 137438953472)
def q11EdgeS002G027082F01AtanIndex : Nat := 0
theorem q11EdgeS002G027082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082F01AtanArgument = q11EdgeS002G027082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082F01AtanArgument = N3.frac (19578090098064168921989) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (19578090098064168921989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19578090098064168921989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082F01AtanMagnitude = N3.frac (19578090098064168921989) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19578090098064168921989 : Int) * 946214477550000000000 = (19578090098064168921989 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082F01AtanArgument = q11EdgeS002G027082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082F01AtanMagnitude = q11EdgeS002G027082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G027082F01AtanMagnitude = N3.frac (19578090098064168921989) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (19578090098064168921989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18631875620514168921988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (19578090098064168921989 : Int) = (946214477550000000000 : Int) * 1 * (19578090098064168921989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082F01AtanMagnitude) = N3.frac (946214477550000000000) (19578090098064168921989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082F01AtanReduced = N3.frac (946214477550000000000) (19578090098064168921989) := rfl
  have hInt14 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 19578090098064168921989 = (946214477550000000000 : Int) * 19578090098064168921989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082F01AtanMagnitude) = q11EdgeS002G027082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082F01AtanIndex_exact : atIdx q11EdgeS002G027082F01AtanReduced = q11EdgeS002G027082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G027082F01AtanReduced = N3.frac (946214477550000000000) (19578090098064168921989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19578090098064168921989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19578090098064168921988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (946214477550000000000 : Int) * 8 < (1 : Int) * 19578090098064168921989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12008374277664168921988 rfl
  have hBridge13 : q11EdgeS002G027082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082F01AtanIndex]
theorem q11EdgeS002G027082F01AtanRatio_exact : (q11EdgeS002G027082F01AtanReduced - (q11EdgeS002G027082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082F01AtanReduced * ((q11EdgeS002G027082F01AtanIndex : Rat) / 4)) = q11EdgeS002G027082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G027082F01AtanReduced = N3.frac (946214477550000000000) (19578090098064168921989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 1 - (0 : Int) * 19578090098064168921989) * (19578090098064168921989 : Int) = (946214477550000000000 : Int) * 19578090098064168921989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082F01AtanReduced - ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (946214477550000000000) (19578090098064168921989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19578090098064168921989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082F01AtanReduced * ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082F01AtanReduced * ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (946214477550000000000 : Int) * 1 * (19578090098064168921989 : Int) = (946214477550000000000 : Int) * 19578090098064168921989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F01AtanReduced - ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F01AtanReduced * ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (946214477550000000000) (19578090098064168921989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082F01AtanRatio = N3.frac (946214477550000000000) (19578090098064168921989) := rfl
  have hInt35 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19578090098064168921989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (946214477550000000000 : Int) * 19578090098064168921989 = (946214477550000000000 : Int) * 19578090098064168921989 := rfl
  have hBridge38 : ((q11EdgeS002G027082F01AtanReduced - ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F01AtanReduced * ((q11EdgeS002G027082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082F01AtanDown_exact : rdn q11EdgeS002G027082F01AtanRatio = q11EdgeS002G027082F01AtanDown := by
  have hBridge1 : q11EdgeS002G027082F01AtanRatio = N3.frac (946214477550000000000) (19578090098064168921989) := rfl
  have hInt2 : 0 < (19578090098064168921989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53139699287 : Int) * 19578090098064168921989 ≤ (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11295631084733578078157 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 < ((53139699287 : Int)+1) * 19578090098064168921989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8282459013330590843831 rfl
  have hBridge5 : (rdn q11EdgeS002G027082F01AtanRatio) = N3.frac (53139699287) 1099511627776 := root129_rdn_cert (53139699287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53139699287 : Int) * 1099511627776 = (53139699287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082F01AtanRatio) = q11EdgeS002G027082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082F01AtanUp_exact : rup q11EdgeS002G027082F01AtanRatio = q11EdgeS002G027082F01AtanUp := by
  have hBridge1 : q11EdgeS002G027082F01AtanRatio = N3.frac (946214477550000000000) (19578090098064168921989) := rfl
  have hInt2 : 0 < (19578090098064168921989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53139699288 : Int)-1) * 19578090098064168921989 < (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11295631084733578078156 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 ≤ (53139699288 : Int) * 19578090098064168921989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8282459013330590843832 rfl
  have hBridge5 : (rup q11EdgeS002G027082F01AtanRatio) = N3.frac (53139699288) 1099511627776 := root129_rup_cert (53139699288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F01AtanUp = N3.frac (6642462411) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53139699288 : Int) * 137438953472 = (6642462411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082F01AtanRatio) = q11EdgeS002G027082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082F01AtanH0 : Rat := ((8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G027082F01AtanH1 : Rat := ((2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G027082F01AtanH2 : Rat := ((1222385840973530349505612537413531996547034160851372535081276032366216649013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G027082F01AtanH3 : Rat := ((144426302000791847350749820633804502913165781890079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G027082F01AtanH4 : Rat := ((13272769566998105826992615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F01AtanP1 : Rat := ((2823827640312788308369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082F01AtanP2 : Rat := ((7974002542194490141380287564172340635440161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082F01AtanP3 : Rat := ((22517208782573242283040283891172917003771324156788606488915007409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082F01AtanP4 : Rat := ((63584716542924191527558531265896588951276946994216229116794605083539526477678211705921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082F01AtanP5 : Rat := ((179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082F01AtanP6 : Rat := ((507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082F01AtanH6_exact : hsum (-q11EdgeS002G027082F01AtanDown ^ 2) 6 0 = q11EdgeS002G027082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge8 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (-2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082F01AtanH5_exact : hsum (-q11EdgeS002G027082F01AtanDown ^ 2) 5 1 = q11EdgeS002G027082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge8 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (-2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2823827640312788308369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH6)) = q11EdgeS002G027082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F01AtanDown ^ 2) 5 0 q11EdgeS002G027082F01AtanH6 q11EdgeS002G027082F01AtanH5 q11EdgeS002G027082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ccf027b06785d428 : q11EdgeS002G027082F01AtanH4 = N3.frac (13272769566998105826992615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanH4_exact : hsum (-q11EdgeS002G027082F01AtanDown ^ 2) 4 2 = q11EdgeS002G027082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge8 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (-2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F01AtanH4 = N3.frac (13272769566998105826992615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccf027b06785d428
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2823827640312788308369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2823827640312788308369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH5) = N3.frac (-2823827640312788308369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2823827640312788308369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272769566998105826992615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH5)) = N3.frac (13272769566998105826992615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272769566998105826992615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272769566998105826992615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH5)) = q11EdgeS002G027082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F01AtanDown ^ 2) 4 1 q11EdgeS002G027082F01AtanH5 q11EdgeS002G027082F01AtanH4 q11EdgeS002G027082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e071a70ec0e12a89 : q11EdgeS002G027082F01AtanH3 = N3.frac (144426302000791847350749820633804502913165781890079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanH3_exact : hsum (-q11EdgeS002G027082F01AtanDown ^ 2) 3 3 = q11EdgeS002G027082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge8 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (-2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F01AtanH3 = N3.frac (144426302000791847350749820633804502913165781890079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e071a70ec0e12a89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F01AtanH4 = N3.frac (13272769566998105826992615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccf027b06785d428
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2823827640312788308369 : Int) * (13272769566998105826992615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-37480013566791650202139686443930861824505694935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH4) = N3.frac (-37480013566791650202139686443930861824505694935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-37480013566791650202139686443930861824505694935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144426302000791847350749820633804502913165781890079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH4)) = N3.frac (144426302000791847350749820633804502913165781890079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144426302000791847350749820633804502913165781890079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144426302000791847350749820633804502913165781890079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH4)) = q11EdgeS002G027082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F01AtanDown ^ 2) 3 2 q11EdgeS002G027082F01AtanH4 q11EdgeS002G027082F01AtanH3 q11EdgeS002G027082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac1e97de646ae691 : q11EdgeS002G027082F01AtanH2 = N3.frac (1222385840973530349505612537413531996547034160851372535081276032366216649013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanH2_exact : hsum (-q11EdgeS002G027082F01AtanDown ^ 2) 2 4 = q11EdgeS002G027082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge8 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (-2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F01AtanH2 = N3.frac (1222385840973530349505612537413531996547034160851372535081276032366216649013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac1e97de646ae691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F01AtanH3 = N3.frac (144426302000791847350749820633804502913165781890079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e071a70ec0e12a89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2823827640312788308369 : Int) * (144426302000791847350749820633804502913165781890079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-407834983577998179122526120262106984282435936686280579399413025913771151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH3) = N3.frac (-407834983577998179122526120262106984282435936686280579399413025913771151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-407834983577998179122526120262106984282435936686280579399413025913771151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222385840973530349505612537413531996547034160851372535081276032366216649013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH3)) = N3.frac (1222385840973530349505612537413531996547034160851372535081276032366216649013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222385840973530349505612537413531996547034160851372535081276032366216649013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222385840973530349505612537413531996547034160851372535081276032366216649013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH3)) = q11EdgeS002G027082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F01AtanDown ^ 2) 2 3 q11EdgeS002G027082F01AtanH3 q11EdgeS002G027082F01AtanH2 q11EdgeS002G027082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3783abd1225c6f0 : q11EdgeS002G027082F01AtanH1 = N3.frac (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanH1_exact : hsum (-q11EdgeS002G027082F01AtanDown ^ 2) 1 5 = q11EdgeS002G027082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge8 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (-2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F01AtanH1 = N3.frac (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3783abd1225c6f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F01AtanH2 = N3.frac (1222385840973530349505612537413531996547034160851372535081276032366216649013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac1e97de646ae691
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2823827640312788308369 : Int) * (1222385840973530349505612537413531996547034160851372535081276032366216649013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3451806924868047508685137024406607642922636019245713660816133166745156613800861117269340083489797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH2) = N3.frac (-3451806924868047508685137024406607642922636019245713660816133166745156613800861117269340083489797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3451806924868047508685137024406607642922636019245713660816133166745156613800861117269340083489797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH2)) = N3.frac (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH2)) = q11EdgeS002G027082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F01AtanDown ^ 2) 1 4 q11EdgeS002G027082F01AtanH2 q11EdgeS002G027082F01AtanH1 q11EdgeS002G027082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc76780da7a168cb : q11EdgeS002G027082F01AtanH0 = N3.frac (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanH0_exact : hsum (-q11EdgeS002G027082F01AtanDown ^ 2) 0 6 = q11EdgeS002G027082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge8 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (-2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F01AtanH0 = N3.frac (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc76780da7a168cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F01AtanH1 = N3.frac (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3783abd1225c6f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2823827640312788308369 : Int) * (2463613219563783097657564933601426084723201087302688235628016923867918626662838974159251870328255483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6956819104444188865553112605812816183475320851529945027773256286294289017200114983722956255596939402407524497270419037227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH1) = N3.frac (-6956819104444188865553112605812816183475320851529945027773256286294289017200114983722956255596939402407524497270419037227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6956819104444188865553112605812816183475320851529945027773256286294289017200114983722956255596939402407524497270419037227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH1)) = N3.frac (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F01AtanDown ^ 2)) * q11EdgeS002G027082F01AtanH1)) = q11EdgeS002G027082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F01AtanDown ^ 2) 0 5 q11EdgeS002G027082F01AtanH1 q11EdgeS002G027082F01AtanH0 q11EdgeS002G027082F01AtanH1_exact hBridge33
theorem q11EdgeS002G027082F01AtanP0_exact : (q11EdgeS002G027082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e2832bc2f556db8 : q11EdgeS002G027082F01AtanP1 = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanP1_exact : (q11EdgeS002G027082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G027082F01AtanP1 = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e2832bc2f556db8
  have hBridge2 : q11EdgeS002G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge10 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2823827640312788308369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01AtanP0 * (q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2823827640312788308369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2823827640312788308369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F01AtanP0 * (q11EdgeS002G027082F01AtanDown ^ 2)) = q11EdgeS002G027082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01AtanDown ^ 2) 0 q11EdgeS002G027082F01AtanP0 q11EdgeS002G027082F01AtanP1 q11EdgeS002G027082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c7b19449dea4f376 : q11EdgeS002G027082F01AtanP2 = N3.frac (7974002542194490141380287564172340635440161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanP2_exact : (q11EdgeS002G027082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G027082F01AtanP2 = N3.frac (7974002542194490141380287564172340635440161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7b19449dea4f376
  have hBridge2 : q11EdgeS002G027082F01AtanP1 = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e2832bc2f556db8
  have hBridge3 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge10 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2823827640312788308369 : Int) * (2823827640312788308369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7974002542194490141380287564172340635440161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01AtanP1 * (q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (7974002542194490141380287564172340635440161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7974002542194490141380287564172340635440161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7974002542194490141380287564172340635440161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F01AtanP1 * (q11EdgeS002G027082F01AtanDown ^ 2)) = q11EdgeS002G027082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01AtanDown ^ 2) 1 q11EdgeS002G027082F01AtanP1 q11EdgeS002G027082F01AtanP2 q11EdgeS002G027082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_45738cb6917ec23a : q11EdgeS002G027082F01AtanP3 = N3.frac (22517208782573242283040283891172917003771324156788606488915007409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanP3_exact : (q11EdgeS002G027082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G027082F01AtanP3 = N3.frac (22517208782573242283040283891172917003771324156788606488915007409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45738cb6917ec23a
  have hBridge2 : q11EdgeS002G027082F01AtanP2 = N3.frac (7974002542194490141380287564172340635440161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7b19449dea4f376
  have hBridge3 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge10 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7974002542194490141380287564172340635440161 : Int) * (2823827640312788308369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (22517208782573242283040283891172917003771324156788606488915007409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01AtanP2 * (q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (22517208782573242283040283891172917003771324156788606488915007409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22517208782573242283040283891172917003771324156788606488915007409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (22517208782573242283040283891172917003771324156788606488915007409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F01AtanP2 * (q11EdgeS002G027082F01AtanDown ^ 2)) = q11EdgeS002G027082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01AtanDown ^ 2) 2 q11EdgeS002G027082F01AtanP2 q11EdgeS002G027082F01AtanP3 q11EdgeS002G027082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9f934c6935cd8e02 : q11EdgeS002G027082F01AtanP4 = N3.frac (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanP4_exact : (q11EdgeS002G027082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G027082F01AtanP4 = N3.frac (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f934c6935cd8e02
  have hBridge2 : q11EdgeS002G027082F01AtanP3 = N3.frac (22517208782573242283040283891172917003771324156788606488915007409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45738cb6917ec23a
  have hBridge3 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge10 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22517208782573242283040283891172917003771324156788606488915007409 : Int) * (2823827640312788308369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01AtanP3 * (q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F01AtanP3 * (q11EdgeS002G027082F01AtanDown ^ 2)) = q11EdgeS002G027082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01AtanDown ^ 2) 3 q11EdgeS002G027082F01AtanP3 q11EdgeS002G027082F01AtanP4 q11EdgeS002G027082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d83b3e1520aa76a : q11EdgeS002G027082F01AtanP5 = N3.frac (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanP5_exact : (q11EdgeS002G027082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G027082F01AtanP5 = N3.frac (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d83b3e1520aa76a
  have hBridge2 : q11EdgeS002G027082F01AtanP4 = N3.frac (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f934c6935cd8e02
  have hBridge3 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge10 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63584716542924191527558531265896588951276946994216229116794605083539526477678211705921 : Int) * (2823827640312788308369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01AtanP4 * (q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F01AtanP4 * (q11EdgeS002G027082F01AtanDown ^ 2)) = q11EdgeS002G027082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01AtanDown ^ 2) 4 q11EdgeS002G027082F01AtanP4 q11EdgeS002G027082F01AtanP5 q11EdgeS002G027082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef42ee0058e92577 : q11EdgeS002G027082F01AtanP6 = N3.frac (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanP6_exact : (q11EdgeS002G027082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G027082F01AtanP6 = N3.frac (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef42ee0058e92577
  have hBridge2 : q11EdgeS002G027082F01AtanP5 = N3.frac (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d83b3e1520aa76a
  have hBridge3 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53139699287 : Int) * (53139699287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2823827640312788308369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F01AtanDown ^ 2) = (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanDown) := pow_two q11EdgeS002G027082F01AtanDown
  have hBridge10 : (q11EdgeS002G027082F01AtanDown ^ 2) = N3.frac (2823827640312788308369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179552280075363134385757229950954972301628446415239959929325167570231731351885313654851524334664083291152849 : Int) * (2823827640312788308369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F01AtanP5 * (q11EdgeS002G027082F01AtanDown ^ 2)) = N3.frac (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F01AtanP5 * (q11EdgeS002G027082F01AtanDown ^ 2)) = q11EdgeS002G027082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F01AtanDown ^ 2) 5 q11EdgeS002G027082F01AtanP5 q11EdgeS002G027082F01AtanP6 q11EdgeS002G027082F01AtanP5_exact hBridge19
def q11EdgeS002G027082F01AtanSeries : QI := ⟨((7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Rat) / (45045 * 2 ^ 520)), ((7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G027082F01AtanShifted : QI := ⟨((7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Rat) / (45045 * 2 ^ 520)), ((7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G027082F01AtanPositive : QI := ⟨((4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G027082F01AtanValue : QI := ⟨((1674010443845 : Rat) / 1099511627776), ((1674010443847 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5b37024b14893b89 : q11EdgeS002G027082F01AtanSeries.lo = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9811e74355abffed : q11EdgeS002G027082F01AtanSeries.hi = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanSeries_exact : atser q11EdgeS002G027082F01AtanRatio = q11EdgeS002G027082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082F01AtanRatio q11EdgeS002G027082F01AtanDown q11EdgeS002G027082F01AtanUp q11EdgeS002G027082F01AtanH0 q11EdgeS002G027082F01AtanP6 q11EdgeS002G027082F01AtanSeries
    q11EdgeS002G027082F01AtanDown_exact q11EdgeS002G027082F01AtanUp_exact q11EdgeS002G027082F01AtanH0_exact q11EdgeS002G027082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F01AtanDown = N3.frac (53139699287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082F01AtanUp = N3.frac (6642462411) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G027082F01AtanH0 = N3.frac (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc76780da7a168cb
  have hBridge7 : q11EdgeS002G027082F01AtanP6 = N3.frac (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef42ee0058e92577
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53139699287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53139699287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (53139699287 : Int) * (8940539008466694074292206818384623328368955251301729526930461414127049721271154624407998192860080646522996966388299645510613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (475097554373613270062912707696569906774291338240533422364093487706868195800846324128320454366224116022800600923887489637682674387032931 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanH0) = N3.frac (475097554373613270062912707696569906774291338240533422364093487706868195800846324128320454366224116022800600923887489637682674387032931) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53139699287 : Int) * (507024691357993555864105426903249115024243370619929128259113323939956968156538556059521423249353033539320199311448177742524893281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26943139629847765222302397822903417615637166429446324644941335851424331331558693611824160104604870619580700681815260621721899341064106790647 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanP6) = N3.frac (26943139629847765222302397822903417615637166429446324644941335851424331331558693611824160104604870619580700681815260621721899341064106790647) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26943139629847765222302397822903417615637166429446324644941335851424331331558693611824160104604870619580700681815260621721899341064106790647 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26943139629847765222302397822903417615637166429446324644941335851424331331558693611824160104604870619580700681815260621721899341064106790647 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanP6) / (13 : Rat)) = N3.frac (26943139629847765222302397822903417615637166429446324644941335851424331331558693611824160104604870619580700681815260621721899341064106790647) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((475097554373613270062912707696569906774291338240533422364093487706868195800846324128320454366224116022800600923887489637682674387032931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26943139629847765222302397822903417615637166429446324644941335851424331331558693611824160104604870619580700681815260621721899341064106790647 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanH0) - ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanP6) / (13 : Rat))) = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((475097554373613270062912707696569906774291338240533422364093487706868195800846324128320454366224116022800600923887489637682674387032931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26943139629847765222302397822903417615637166429446324644941335851424331331558693611824160104604870619580700681815260621721899341064106790647 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7466650104134341632603447391941210381922755344467443886228665143818188636491094537083695923500884585782864883811171756108199830809386705520184264257592723655983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanH0) + ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanP6) / (13 : Rat))) = N3.frac (7466650104134341632603447391941210381922755344467443886228665143818188636491094537083695923500884585782864883811171756108199830809386705520184264257592723655983) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6642462411 : Int) * 1099511627776 - (53139699287 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G027082F01AtanUp - q11EdgeS002G027082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7466650104134341632603447391941210381922755344467443886228665143818188636491094537083695923500884585782864883811171756108199830809386705520184264257592723655983 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanH0) + ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F01AtanUp - q11EdgeS002G027082F01AtanDown)) = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082F01AtanSeries.lo = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b37024b14893b89
  have hBridge52 : q11EdgeS002G027082F01AtanSeries.hi = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9811e74355abffed
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanH0) - ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanP6) / (13 : Rat))) = q11EdgeS002G027082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanH0) + ((q11EdgeS002G027082F01AtanDown * q11EdgeS002G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F01AtanUp - q11EdgeS002G027082F01AtanDown)) = q11EdgeS002G027082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cf1a3fe3344b863f : q11EdgeS002G027082F01AtanShifted.lo = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f3c6a07ce0adc1a : q11EdgeS002G027082F01AtanShifted.hi = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanShifted_exact : atanS q11EdgeS002G027082F01AtanReduced = q11EdgeS002G027082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082F01AtanReduced q11EdgeS002G027082F01AtanRatio q11EdgeS002G027082F01AtanIndex q11EdgeS002G027082F01AtanSeries q11EdgeS002G027082F01AtanShifted
    q11EdgeS002G027082F01AtanIndex_exact q11EdgeS002G027082F01AtanRatio_exact q11EdgeS002G027082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F01AtanSeries.lo = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b37024b14893b89
  have hBridge5 : q11EdgeS002G027082F01AtanSeries.hi = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9811e74355abffed
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082F01AtanSeries.lo) = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082F01AtanSeries.hi) = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082F01AtanShifted.lo = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf1a3fe3344b863f
  have hBridge17 : q11EdgeS002G027082F01AtanShifted.hi = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f3c6a07ce0adc1a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082F01AtanSeries.lo) = q11EdgeS002G027082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082F01AtanSeries.hi) = q11EdgeS002G027082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c8acdb8791b46dbf : q11EdgeS002G027082F01AtanPositive.lo = N3.frac (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa36b10deb422343 : q11EdgeS002G027082F01AtanPositive.hi = N3.frac (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F01AtanPositive_exact : atanP q11EdgeS002G027082F01AtanMagnitude = q11EdgeS002G027082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082F01AtanMagnitude q11EdgeS002G027082F01AtanReduced q11EdgeS002G027082F01AtanShifted q11EdgeS002G027082F01AtanPositive
    q11EdgeS002G027082F01AtanReduced_exact q11EdgeS002G027082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F01AtanMagnitude = N3.frac (19578090098064168921989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (19578090098064168921989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18631875620514168921988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082F01AtanShifted.lo = N3.frac (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf1a3fe3344b863f
  have hBridge24 : q11EdgeS002G027082F01AtanShifted.hi = N3.frac (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f3c6a07ce0adc1a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7466650104274960796052431262003794429138788520709889489565008769308639361737419407058832265859203774195359879652066160220563592137712159584657805069214564633903 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F01AtanShifted.hi) = N3.frac (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7466650104134341445887489757096197391367138431746759809863101787755158847047637086713079795799137855841435358899418362413944105829630596987421830683332664472273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F01AtanShifted.lo) = N3.frac (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082F01AtanPositive.lo = N3.frac (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8acdb8791b46dbf
  have hBridge46 : q11EdgeS002G027082F01AtanPositive.hi = N3.frac (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa36b10deb422343
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F01AtanShifted.hi) = q11EdgeS002G027082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F01AtanShifted.lo) = q11EdgeS002G027082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082F01AtanValue_exact : atanI q11EdgeS002G027082F01AtanArgument = q11EdgeS002G027082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082F01AtanArgument q11EdgeS002G027082F01AtanMagnitude q11EdgeS002G027082F01AtanPositive q11EdgeS002G027082F01AtanValue
    q11EdgeS002G027082F01AtanMagnitude_exact q11EdgeS002G027082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F01AtanArgument = N3.frac (19578090098064168921989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (19578090098064168921989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19578090098064168921989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F01AtanPositive.lo = N3.frac (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8acdb8791b46dbf
  have hBridge10 : q11EdgeS002G027082F01AtanPositive.hi = N3.frac (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa36b10deb422343
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674010443845 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18667896439737147068559030634039381087609838454896312337409439935081127002348217191641153745842820262470346577309903477894426489731798781632491881715349440112748749737951232 rfl
  have hInt13 : (4489859547011317815635317311426583978549834840818499540978858635719719365862395435214965508199584331904021768862212789593170957682825627463366215572228753510820110930071780557 : Int) * 1099511627776 < ((1674010443845 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2930329702213897063626323567237944695144362980825300756508087753582725810178623089302696872430564234914763467153208964494309399932456351820111178623553488959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G027082F01AtanPositive.lo) = N3.frac (1674010443845) 1099511627776 := root129_rdn_cert (1674010443845 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674010443847 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18671828369462755389308347427027144844894586259676080793146708886220698062749657319150425128825946983785970329722718564305149372723137290478066613384373945878453218101428223 rfl
  have hInt17 : (4489859547013999916902903133177397564294693570995419155263024232954271148377067072495301591646095304127753310844608645475415072886199626119123001427703225379582575315312968499 : Int) * 1099511627776 ≤ (1674010443847 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2930325770284171455305574250444956931387078233020520988052350484631586239118221649175187601047581108193447843400796149407898677049465013311265603891884464454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G027082F01AtanPositive.hi) = N3.frac (1674010443847) 1099511627776 := root129_rup_cert (1674010443847 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082F01AtanValue.lo = N3.frac (1674010443845) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082F01AtanValue.hi = N3.frac (1674010443847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674010443845 : Int) * 1099511627776 = (1674010443845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082F01AtanPositive.lo) = q11EdgeS002G027082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674010443847 : Int) * 1099511627776 = (1674010443847 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082F01AtanPositive.hi) = q11EdgeS002G027082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082F01 : EV := ⟨⟨((1851180527119 : Rat) / 1099511627776), ((462795131781 : Rat) / 274877906944)⟩, ⟨((747301638141 : Rat) / 549755813888), ((1494603276283 : Rat) / 1099511627776)⟩, ⟨((1674010443845 : Rat) / 1099511627776), ((1674010443847 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082F01AtU_exact : edge q11EdgeS002G027082F01U q11EdgeS002G027082Y = q11EdgeS002G027082F01 := by
  refine q11Edge082_exact q11EdgeS002G027082F01U q11EdgeS002G027082Y q11EdgeS002G027082F01LogArgument q11EdgeS002G027082F01AtanArgument q11EdgeS002G027082F01LogValue q11EdgeS002G027082F01AtanValue q11EdgeS002G027082F01
    q11EdgeS002G027082F01LogArgument_exact q11EdgeS002G027082F01AtanArgument_exact q11EdgeS002G027082F01LogValue_exact q11EdgeS002G027082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F01U = N3.frac (19578090098064168921989) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (19578090098064168921989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19578090098064168921989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082F01LogValue.lo = N3.frac (747301638141) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G027082F01LogValue.hi = N3.frac (1494603276283) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747301638141 : Int) * (549755813888 : Int) = (747301638141 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.lo) = N3.frac (747301638141) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1494603276283 : Int) * (1099511627776 : Int) = (1494603276283 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.hi) = N3.frac (1494603276283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082F01AtanValue.lo = N3.frac (1674010443845) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082F01AtanValue.hi = N3.frac (1674010443847) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747301638141 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197545824253 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.lo) - (1 : Rat)) = N3.frac (197545824253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19578090098064168921989 : Int) * (197545824253 : Int) * (2767550961107984085759652003840000 : Int) = (3867569945721583849379743461199217 : Int) * 5034145872028573805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.lo) - (1 : Rat))) = N3.frac (3867569945721583849379743461199217) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1674010443845 : Int) * (8648596753462450267998912512 : Int) = (2474957683650062950280859375 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.lo) = N3.frac (2474957683650062950280859375) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3867569945721583849379743461199217 : Int) * 8648596753462450267998912512 + (2474957683650062950280859375 : Int) * 2767550961107984085759652003840000) * (2767550961107984085759652003840000 : Int) = (4659556404489603993469618461199217 : Int) * 2767550961107984085759652003840000 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.lo)) = N3.frac (4659556404489603993469618461199217) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1494603276283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395091648507 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.hi) - (1 : Rat)) = N3.frac (395091648507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19578090098064168921989 : Int) * (395091648507 : Int) * (5535101922215968171519304007680000 : Int) = (7735139891462745788857551091320423 : Int) * 5034145872028573805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.hi) - (1 : Rat))) = N3.frac (7735139891462745788857551091320423) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1674010443847 : Int) * (8648596753462450267998912512 : Int) = (2474957683653019870523203125 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.hi) = N3.frac (2474957683653019870523203125) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7735139891462745788857551091320423 : Int) * 8648596753462450267998912512 + (2474957683653019870523203125 : Int) * 5535101922215968171519304007680000) * (5535101922215968171519304007680000 : Int) = (9319112809000678505992401091320423 : Int) * 5535101922215968171519304007680000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.hi)) = N3.frac (9319112809000678505992401091320423) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2767550961107984085759652003840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1851180527119 : Int) * 2767550961107984085759652003840000 ≤ (4659556404489603993469618461199217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1877313173394370264275568549691392 rfl
  have hInt80 : (4659556404489603993469618461199217 : Int) * 1099511627776 < ((1851180527119 : Int)+1) * 2767550961107984085759652003840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890237787713613821484083454148607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.lo))) = N3.frac (1851180527119) 1099511627776 := root129_rdn_cert (1851180527119 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5535101922215968171519304007680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1851180527124 : Int)-1) * 5535101922215968171519304007680000 < (9319112809000678505992401091320423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5221304011265025497248277618229247 rfl
  have hInt84 : (9319112809000678505992401091320423 : Int) * 1099511627776 ≤ (1851180527124 : Int) * 5535101922215968171519304007680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313797910950942674271026389450752 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.hi))) = N3.frac (1851180527124) 1099511627776 := root129_rup_cert (1851180527124 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082F01.g.lo = N3.frac (1851180527119) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1851180527119 : Int) * 1099511627776 = (1851180527119 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.lo))) = q11EdgeS002G027082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082F01.g.hi = N3.frac (462795131781) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1851180527124 : Int) * 274877906944 = (462795131781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F01AtanValue.hi))) = q11EdgeS002G027082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082F01.l.lo = N3.frac (747301638141) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747301638141 : Int) * 549755813888 = (747301638141 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.lo) = q11EdgeS002G027082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082F01.l.hi = N3.frac (1494603276283) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1494603276283 : Int) * 1099511627776 = (1494603276283 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F01LogValue.hi) = q11EdgeS002G027082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082F01.a.lo = N3.frac (1674010443845) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674010443845 : Int) * 1099511627776 = (1674010443845 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082F01AtanValue.lo = q11EdgeS002G027082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082F01.a.hi = N3.frac (1674010443847) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674010443847 : Int) * 1099511627776 = (1674010443847 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082F01AtanValue.hi = q11EdgeS002G027082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082F01_exact : edge (q11EdgeS002G027082X + frequencyEdge 1) q11EdgeS002G027082Y = q11EdgeS002G027082F01 := by
  rw [q11EdgeS002G027082F01U_exact]
  exact q11EdgeS002G027082F01AtU_exact

end Li2Lean.P0.Q11Data
end
