/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G035.Coordinates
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
def q11EdgeS003G035082F01U : Rat := ((19862634118391146680149 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082F01LogArgument : Rat := ((400946957414360280545295417172555584110662201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082F01AtanArgument : Rat := ((19862634118391146680149 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082F01U_exact : q11EdgeS003G035082X + frequencyEdge 1 = q11EdgeS003G035082F01U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 2 + (3 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (19862634118391146680149 : Int) * 5244950450726883005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G035082X + frequencyEdge 1) = N3.frac (19862634118391146680149) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082F01U = N3.frac (19862634118391146680149) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19862634118391146680149 : Int) * 5244950450726883005000 = (19862634118391146680149 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X + frequencyEdge 1) = q11EdgeS003G035082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082F01LogArgument_exact : q11EdgeS003G035082F01U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082F01LogArgument := by
  have hBridge1 : q11EdgeS003G035082F01U = N3.frac (19862634118391146680149) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19862634118391146680149 : Int) * (19862634118391146680149 : Int) * (27509505230580133188872563402957830025000000 : Int) = (394524234121076044712692917172555584110662201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082F01U * q11EdgeS003G035082F01U) = N3.frac (394524234121076044712692917172555584110662201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01U ^ 2) = (q11EdgeS003G035082F01U * q11EdgeS003G035082F01U) := pow_two q11EdgeS003G035082F01U
  have hBridge8 : (q11EdgeS003G035082F01U ^ 2) = N3.frac (394524234121076044712692917172555584110662201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((394524234121076044712692917172555584110662201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (400946957414360280545295417172555584110662201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082F01U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (400946957414360280545295417172555584110662201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082F01LogArgument = N3.frac (400946957414360280545295417172555584110662201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (400946957414360280545295417172555584110662201 : Int) * 27509505230580133188872563402957830025000000 = (400946957414360280545295417172555584110662201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082F01U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082F01AtanArgument_exact : q11EdgeS003G035082F01U / q11EdgeS003G035082Y = q11EdgeS003G035082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G035082F01U = N3.frac (19862634118391146680149) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19862634118391146680149 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (19862634118391146680149 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082F01U / q11EdgeS003G035082Y) = N3.frac (19862634118391146680149) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082F01AtanArgument = N3.frac (19862634118391146680149) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19862634118391146680149 : Int) * 2534309233950000000000 = (19862634118391146680149 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082F01U / q11EdgeS003G035082Y) = q11EdgeS003G035082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082F01LogK : Int := 4
def q11EdgeS003G035082F01LogDown : Rat := ((1001576178177 : Rat) / 1099511627776)
def q11EdgeS003G035082F01LogUp : Rat := ((500788089089 : Rat) / 549755813888)
def q11EdgeS003G035082F01LogY : Rat := ((-97935449599 : Rat) / 2101087805953)
theorem q11EdgeS003G035082F01LogK_exact : logRed q11EdgeS003G035082F01LogArgument = q11EdgeS003G035082F01LogK := by
  have hBridge1 : q11EdgeS003G035082F01LogArgument = N3.frac (400946957414360280545295417172555584110662201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11745805926403357323247274472065452325177801 : Int) * 400946957414360280545295417172555584110662201 + (-171193378764801309060041425231942325142652687 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082F01LogArgument.num = (400946957414360280545295417172555584110662201 : Int) ∧ q11EdgeS003G035082F01LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (11745805926403357323247274472065452325177801) (-171193378764801309060041425231942325142652687) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 400946957414360280545295417172555584110662201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (400946957414360280545295417172555584110662201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 400946957414360280545295417172555584110662201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (440152083689282131021961014447325280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (400946957414360280545295417172555584110662201 : Int) * 1 * (440152083689282131021961014447325280400000000 : Int) = (400946957414360280545295417172555584110662201 : Int) * 27509505230580133188872563402957830025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082F01LogArgument / pow2z (4 : Int)) = N3.frac (400946957414360280545295417172555584110662201) (440152083689282131021961014447325280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (440152083689282131021961014447325280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440152083689282131021961014447325280399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (400946957414360280545295417172555584110662201 : Int) * 3 ≤ (4 : Int) * 440152083689282131021961014447325280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557767462514047682451957806271634369268013397 rfl
  have hBridge42 : (q11EdgeS003G035082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (440152083689282131021961014447325280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440152083689282131021961014447325280399999999 rfl
  have hInt45 : (2 : Int) * 440152083689282131021961014447325280400000000 ≤ (400946957414360280545295417172555584110662201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322536704864516579591964222623016191531986603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G035082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 400946957414360280545295417172555584110662201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G035082F01LogDown_exact : rdn (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK) = q11EdgeS003G035082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogArgument = N3.frac (400946957414360280545295417172555584110662201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (440152083689282131021961014447325280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (400946957414360280545295417172555584110662201 : Int) * 1 * (440152083689282131021961014447325280400000000 : Int) = (400946957414360280545295417172555584110662201 : Int) * 27509505230580133188872563402957830025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK) = N3.frac (400946957414360280545295417172555584110662201) (440152083689282131021961014447325280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (440152083689282131021961014447325280400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1001576178177 : Int) * 440152083689282131021961014447325280400000000 ≤ (400946957414360280545295417172555584110662201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343569014403904928147637536365792107984894976 rfl
  have hInt18 : (400946957414360280545295417172555584110662201 : Int) * 1099511627776 < ((1001576178177 : Int)+1) * 440152083689282131021961014447325280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96583069285377202874323478081533172415105023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK)) = N3.frac (1001576178177) 1099511627776 := root129_rdn_cert (1001576178177 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F01LogDown = N3.frac (1001576178177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1001576178177 : Int) * 1099511627776 = (1001576178177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK)) = q11EdgeS003G035082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F01LogUp_exact : rup (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK) = q11EdgeS003G035082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogArgument = N3.frac (400946957414360280545295417172555584110662201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (440152083689282131021961014447325280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (400946957414360280545295417172555584110662201 : Int) * 1 * (440152083689282131021961014447325280400000000 : Int) = (400946957414360280545295417172555584110662201 : Int) * 27509505230580133188872563402957830025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK) = N3.frac (400946957414360280545295417172555584110662201) (440152083689282131021961014447325280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (440152083689282131021961014447325280400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1001576178178 : Int)-1) * 440152083689282131021961014447325280400000000 < (400946957414360280545295417172555584110662201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343569014403904928147637536365792107984894975 rfl
  have hInt18 : (400946957414360280545295417172555584110662201 : Int) * 1099511627776 ≤ (1001576178178 : Int) * 440152083689282131021961014447325280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96583069285377202874323478081533172415105024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK)) = N3.frac (1001576178178) 1099511627776 := root129_rup_cert (1001576178178 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F01LogUp = N3.frac (500788089089) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1001576178178 : Int) * 549755813888 = (500788089089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082F01LogArgument / pow2z q11EdgeS003G035082F01LogK)) = q11EdgeS003G035082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F01LogY_exact : logCoordinate q11EdgeS003G035082F01LogDown = q11EdgeS003G035082F01LogY := by
  have hBridge1 : q11EdgeS003G035082F01LogDown = N3.frac (1001576178177) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1001576178177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-97935449599 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082F01LogDown - (1 : Rat)) = N3.frac (-97935449599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1001576178177 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2101087805953 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082F01LogDown + (1 : Rat)) = N3.frac (2101087805953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-97935449599 : Int) * 1099511627776 * (2101087805953 : Int) = (-97935449599 : Int) * 1099511627776 * (2101087805953 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082F01LogDown - (1 : Rat)) / (q11EdgeS003G035082F01LogDown + (1 : Rat))) = N3.frac (-97935449599) (2101087805953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082F01LogDown = ((q11EdgeS003G035082F01LogDown - (1 : Rat)) / (q11EdgeS003G035082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082F01LogDown = N3.frac (-97935449599) (2101087805953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt23 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-97935449599 : Int) * 2101087805953 = (-97935449599 : Int) * 2101087805953 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082F01LogDown = q11EdgeS003G035082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082F01LogH0 : Rat := ((5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812 : Rat) / 5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785)
def q11EdgeS003G035082F01LogH1 : Rat := ((439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427 : Rat) / 1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865)
def q11EdgeS003G035082F01LogH2 : Rat := ((59713571317464426609397724611629763885203384759684495199976789236699906475872 : Rat) / 298104445491055175873321518665419887389484561644246936663595698013035373934985)
def q11EdgeS003G035082F01LogH3 : Rat := ((1932620478716422321042875325059323780326745975617775 : Rat) / 13505480607625511226819757447708332593518088732682933)
def q11EdgeS003G035082F01LogH4 : Rat := ((48646591822161729627967508 : Rat) / 437042426864114746841582691)
def q11EdgeS003G035082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F01LogP1 : Rat := ((9591352288158269260801 : Rat) / 4414569968324391382238209)
def q11EdgeS003G035082F01LogP2 : Rat := ((91994038715558867417432529284290494955161601 : Rat) / 19488428005231617931918841915885039817486419527681)
def q11EdgeS003G035082F01LogP3 : Rat := ((882347233731395952708490218280264451555958121379396934229769702401 : Rat) / 86033029001747525504566094852935032435637680128209794130907849354411363329)
def q11EdgeS003G035082F01LogP4 : Rat := ((8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201 : Rat) / 379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761)
def q11EdgeS003G035082F01LogP5 : Rat := ((81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001 : Rat) / 1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049)
def q11EdgeS003G035082F01LogP6 : Rat := ((778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801 : Rat) / 7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241)
theorem q11EdgeS003G035082F01LogH6_exact : hsum (q11EdgeS003G035082F01LogY ^ 2) 6 0 = q11EdgeS003G035082F01LogH6 := by
  have hBridge1 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt2 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge6 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge8 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082F01LogH5_exact : hsum (q11EdgeS003G035082F01LogY ^ 2) 5 1 = q11EdgeS003G035082F01LogH5 := by
  have hBridge1 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt2 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge6 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge8 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9591352288158269260801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4414569968324391382238209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH6)) = q11EdgeS003G035082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 5 0 q11EdgeS003G035082F01LogH6 q11EdgeS003G035082F01LogH5 q11EdgeS003G035082F01LogH6_exact hBridge32
theorem q11EdgeS003G035082F01LogH4_exact : hsum (q11EdgeS003G035082F01LogY ^ 2) 4 2 = q11EdgeS003G035082F01LogH4 := by
  have hBridge1 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt2 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge6 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge8 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogH4 = N3.frac (48646591822161729627967508) (437042426864114746841582691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48560269651568305204620299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9591352288158269260801 : Int) * (1 : Int) * (48560269651568305204620299 : Int) = (9591352288158269260801 : Int) * 4414569968324391382238209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH5) = N3.frac (9591352288158269260801) (48560269651568305204620299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48560269651568305204620299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437042426864114746841582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48560269651568305204620299 + (9591352288158269260801 : Int) * 9) * (437042426864114746841582691 : Int) = (48646591822161729627967508 : Int) * 9 * 48560269651568305204620299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH5)) = N3.frac (48646591822161729627967508) (437042426864114746841582691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437042426864114746841582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437042426864114746841582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48646591822161729627967508 : Int) * 437042426864114746841582691 = (48646591822161729627967508 : Int) * 437042426864114746841582691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH5)) = q11EdgeS003G035082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 4 1 q11EdgeS003G035082F01LogH5 q11EdgeS003G035082F01LogH4 q11EdgeS003G035082F01LogH5_exact hBridge32
theorem q11EdgeS003G035082F01LogH3_exact : hsum (q11EdgeS003G035082F01LogY ^ 2) 3 3 = q11EdgeS003G035082F01LogH3 := by
  have hBridge1 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt2 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge6 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge8 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogH3 = N3.frac (1932620478716422321042875325059323780326745975617775) (13505480607625511226819757447708332593518088732682933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F01LogH4 = N3.frac (48646591822161729627967508) (437042426864114746841582691) := rfl
  have hInt19 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (437042426864114746841582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1929354372517930175259965349672618941931155533240419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9591352288158269260801 : Int) * (48646591822161729627967508 : Int) * (1929354372517930175259965349672618941931155533240419 : Int) = (466586599784592254701425055243548342227206053908 : Int) * 4414569968324391382238209 * 437042426864114746841582691 := rfl
  have hBridge23 : ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH4) = N3.frac (466586599784592254701425055243548342227206053908) (1929354372517930175259965349672618941931155533240419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1929354372517930175259965349672618941931155533240419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13505480607625511226819757447708332593518088732682933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1929354372517930175259965349672618941931155533240419 + (466586599784592254701425055243548342227206053908 : Int) * 7) * (13505480607625511226819757447708332593518088732682933 : Int) = (1932620478716422321042875325059323780326745975617775 : Int) * 7 * 1929354372517930175259965349672618941931155533240419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH4)) = N3.frac (1932620478716422321042875325059323780326745975617775) (13505480607625511226819757447708332593518088732682933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13505480607625511226819757447708332593518088732682933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13505480607625511226819757447708332593518088732682933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1932620478716422321042875325059323780326745975617775 : Int) * 13505480607625511226819757447708332593518088732682933 = (1932620478716422321042875325059323780326745975617775 : Int) * 13505480607625511226819757447708332593518088732682933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH4)) = q11EdgeS003G035082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 3 2 q11EdgeS003G035082F01LogH4 q11EdgeS003G035082F01LogH3 q11EdgeS003G035082F01LogH4_exact hBridge32
theorem q11EdgeS003G035082F01LogH2_exact : hsum (q11EdgeS003G035082F01LogY ^ 2) 2 4 = q11EdgeS003G035082F01LogH2 := by
  have hBridge1 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt2 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge6 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge8 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogH2 = N3.frac (59713571317464426609397724611629763885203384759684495199976789236699906475872) (298104445491055175873321518665419887389484561644246936663595698013035373934985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F01LogH3 = N3.frac (1932620478716422321042875325059323780326745975617775) (13505480607625511226819757447708332593518088732682933) := rfl
  have hInt19 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13505480607625511226819757447708332593518088732682933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59620889098211035174664303733083977477896912328849387332719139602607074786997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9591352288158269260801 : Int) * (1932620478716422321042875325059323780326745975617775 : Int) * (59620889098211035174664303733083977477896912328849387332719139602607074786997 : Int) = (18536443850678286946684175709157281461294486167021573451529926818566337775 : Int) * 4414569968324391382238209 * 13505480607625511226819757447708332593518088732682933 := rfl
  have hBridge23 : ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH3) = N3.frac (18536443850678286946684175709157281461294486167021573451529926818566337775) (59620889098211035174664303733083977477896912328849387332719139602607074786997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59620889098211035174664303733083977477896912328849387332719139602607074786997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (298104445491055175873321518665419887389484561644246936663595698013035373934985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59620889098211035174664303733083977477896912328849387332719139602607074786997 + (18536443850678286946684175709157281461294486167021573451529926818566337775 : Int) * 5) * (298104445491055175873321518665419887389484561644246936663595698013035373934985 : Int) = (59713571317464426609397724611629763885203384759684495199976789236699906475872 : Int) * 5 * 59620889098211035174664303733083977477896912328849387332719139602607074786997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH3)) = N3.frac (59713571317464426609397724611629763885203384759684495199976789236699906475872) (298104445491055175873321518665419887389484561644246936663595698013035373934985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (298104445491055175873321518665419887389484561644246936663595698013035373934985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (298104445491055175873321518665419887389484561644246936663595698013035373934985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59713571317464426609397724611629763885203384759684495199976789236699906475872 : Int) * 298104445491055175873321518665419887389484561644246936663595698013035373934985 = (59713571317464426609397724611629763885203384759684495199976789236699906475872 : Int) * 298104445491055175873321518665419887389484561644246936663595698013035373934985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH3)) = q11EdgeS003G035082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 2 3 q11EdgeS003G035082F01LogH3 q11EdgeS003G035082F01LogH2 q11EdgeS003G035082F01LogH3_exact hBridge32
theorem q11EdgeS003G035082F01LogH1_exact : hsum (q11EdgeS003G035082F01LogY ^ 2) 1 5 = q11EdgeS003G035082F01LogH1 := by
  have hBridge1 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt2 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge6 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge8 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogH1 = N3.frac (439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427) (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F01LogH2 = N3.frac (59713571317464426609397724611629763885203384759684495199976789236699906475872) (298104445491055175873321518665419887389484561644246936663595698013035373934985) := rfl
  have hInt19 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (298104445491055175873321518665419887389484561644246936663595698013035373934985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9591352288158269260801 : Int) * (59713571317464426609397724611629763885203384759684495199976789236699906475872 : Int) * (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) = (572733898889864425310857838756831739883339261298145518721880849073596580651590791213738094381893472 : Int) * 4414569968324391382238209 * 298104445491055175873321518665419887389484561644246936663595698013035373934985 := rfl
  have hBridge23 : ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH2) = N3.frac (572733898889864425310857838756831739883339261298145518721880849073596580651590791213738094381893472) (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 + (572733898889864425310857838756831739883339261298145518721880849073596580651590791213738094381893472 : Int) * 3) * (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) = (439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427 : Int) * 3 * 1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH2)) = N3.frac (439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427) (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427 : Int) * 1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 = (439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427 : Int) * 1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH2)) = q11EdgeS003G035082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 1 4 q11EdgeS003G035082F01LogH2 q11EdgeS003G035082F01LogH1 q11EdgeS003G035082F01LogH2_exact hBridge32
theorem q11EdgeS003G035082F01LogH0_exact : hsum (q11EdgeS003G035082F01LogY ^ 2) 0 6 = q11EdgeS003G035082F01LogH0 := by
  have hBridge1 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt2 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge6 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge8 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F01LogH0 = N3.frac (5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812) (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F01LogH1 = N3.frac (439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427) (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865) := rfl
  have hInt19 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9591352288158269260801 : Int) * (439240378061825766147151380406854385653010960379520646100625504655949573380130401499254973324031507427 : Int) * (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) = (4212909205174795817542630278232206321484680647176139721699690543390060515137762342963842364313102990924262883505705031469027 : Int) * 4414569968324391382238209 * 1316002932488807705165521567704292661739382863354667501745710871420627930398436432124123705688948841865 := rfl
  have hBridge23 : ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH1) = N3.frac (4212909205174795817542630278232206321484680647176139721699690543390060515137762342963842364313102990924262883505705031469027) (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 + (4212909205174795817542630278232206321484680647176139721699690543390060515137762342963842364313102990924262883505705031469027 : Int) * 1) * (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) = (5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812 : Int) * 1 * 5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH1)) = N3.frac (5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812) (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812 : Int) * 5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 = (5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812 : Int) * 5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F01LogY ^ 2) * q11EdgeS003G035082F01LogH1)) = q11EdgeS003G035082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 0 5 q11EdgeS003G035082F01LogH1 q11EdgeS003G035082F01LogH0 q11EdgeS003G035082F01LogH1_exact hBridge32
theorem q11EdgeS003G035082F01LogP0_exact : (q11EdgeS003G035082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F01LogP0 := by
  have hBridge1 : q11EdgeS003G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082F01LogP1_exact : (q11EdgeS003G035082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F01LogP1 := by
  have hBridge1 : q11EdgeS003G035082F01LogP1 = N3.frac (9591352288158269260801) (4414569968324391382238209) := rfl
  have hBridge2 : q11EdgeS003G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt4 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge8 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge10 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9591352288158269260801 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 1 * 4414569968324391382238209 := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogP0 * (q11EdgeS003G035082F01LogY ^ 2)) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9591352288158269260801 : Int) * 4414569968324391382238209 = (9591352288158269260801 : Int) * 4414569968324391382238209 := rfl
  have hBridge19 : (q11EdgeS003G035082F01LogP0 * (q11EdgeS003G035082F01LogY ^ 2)) = q11EdgeS003G035082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 0 q11EdgeS003G035082F01LogP0 q11EdgeS003G035082F01LogP1 q11EdgeS003G035082F01LogP0_exact hBridge19
theorem q11EdgeS003G035082F01LogP2_exact : (q11EdgeS003G035082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F01LogP2 := by
  have hBridge1 : q11EdgeS003G035082F01LogP2 = N3.frac (91994038715558867417432529284290494955161601) (19488428005231617931918841915885039817486419527681) := rfl
  have hBridge2 : q11EdgeS003G035082F01LogP1 = N3.frac (9591352288158269260801) (4414569968324391382238209) := rfl
  have hBridge3 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt4 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge8 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge10 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge9.trans hBridge8
  have hInt11 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19488428005231617931918841915885039817486419527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9591352288158269260801 : Int) * (9591352288158269260801 : Int) * (19488428005231617931918841915885039817486419527681 : Int) = (91994038715558867417432529284290494955161601 : Int) * 4414569968324391382238209 * 4414569968324391382238209 := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogP1 * (q11EdgeS003G035082F01LogY ^ 2)) = N3.frac (91994038715558867417432529284290494955161601) (19488428005231617931918841915885039817486419527681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19488428005231617931918841915885039817486419527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19488428005231617931918841915885039817486419527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91994038715558867417432529284290494955161601 : Int) * 19488428005231617931918841915885039817486419527681 = (91994038715558867417432529284290494955161601 : Int) * 19488428005231617931918841915885039817486419527681 := rfl
  have hBridge19 : (q11EdgeS003G035082F01LogP1 * (q11EdgeS003G035082F01LogY ^ 2)) = q11EdgeS003G035082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 1 q11EdgeS003G035082F01LogP1 q11EdgeS003G035082F01LogP2 q11EdgeS003G035082F01LogP1_exact hBridge19
theorem q11EdgeS003G035082F01LogP3_exact : (q11EdgeS003G035082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F01LogP3 := by
  have hBridge1 : q11EdgeS003G035082F01LogP3 = N3.frac (882347233731395952708490218280264451555958121379396934229769702401) (86033029001747525504566094852935032435637680128209794130907849354411363329) := rfl
  have hBridge2 : q11EdgeS003G035082F01LogP2 = N3.frac (91994038715558867417432529284290494955161601) (19488428005231617931918841915885039817486419527681) := rfl
  have hBridge3 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt4 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge8 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge10 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge9.trans hBridge8
  have hInt11 : (19488428005231617931918841915885039817486419527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86033029001747525504566094852935032435637680128209794130907849354411363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91994038715558867417432529284290494955161601 : Int) * (9591352288158269260801 : Int) * (86033029001747525504566094852935032435637680128209794130907849354411363329 : Int) = (882347233731395952708490218280264451555958121379396934229769702401 : Int) * 19488428005231617931918841915885039817486419527681 * 4414569968324391382238209 := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogP2 * (q11EdgeS003G035082F01LogY ^ 2)) = N3.frac (882347233731395952708490218280264451555958121379396934229769702401) (86033029001747525504566094852935032435637680128209794130907849354411363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86033029001747525504566094852935032435637680128209794130907849354411363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86033029001747525504566094852935032435637680128209794130907849354411363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (882347233731395952708490218280264451555958121379396934229769702401 : Int) * 86033029001747525504566094852935032435637680128209794130907849354411363329 = (882347233731395952708490218280264451555958121379396934229769702401 : Int) * 86033029001747525504566094852935032435637680128209794130907849354411363329 := rfl
  have hBridge19 : (q11EdgeS003G035082F01LogP2 * (q11EdgeS003G035082F01LogY ^ 2)) = q11EdgeS003G035082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 2 q11EdgeS003G035082F01LogP2 q11EdgeS003G035082F01LogP3 q11EdgeS003G035082F01LogP2_exact hBridge19
theorem q11EdgeS003G035082F01LogP4_exact : (q11EdgeS003G035082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F01LogP4 := by
  have hBridge1 : q11EdgeS003G035082F01LogP4 = N3.frac (8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201) (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761) := rfl
  have hBridge2 : q11EdgeS003G035082F01LogP3 = N3.frac (882347233731395952708490218280264451555958121379396934229769702401) (86033029001747525504566094852935032435637680128209794130907849354411363329) := rfl
  have hBridge3 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt4 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge8 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge10 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge9.trans hBridge8
  have hInt11 : (86033029001747525504566094852935032435637680128209794130907849354411363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882347233731395952708490218280264451555958121379396934229769702401 : Int) * (9591352288158269260801 : Int) * (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 : Int) = (8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201 : Int) * 86033029001747525504566094852935032435637680128209794130907849354411363329 * 4414569968324391382238209 := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogP3 * (q11EdgeS003G035082F01LogY ^ 2)) = N3.frac (8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201) (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201 : Int) * 379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 = (8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201 : Int) * 379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 := rfl
  have hBridge19 : (q11EdgeS003G035082F01LogP3 * (q11EdgeS003G035082F01LogY ^ 2)) = q11EdgeS003G035082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 3 q11EdgeS003G035082F01LogP3 q11EdgeS003G035082F01LogP4 q11EdgeS003G035082F01LogP3_exact hBridge19
theorem q11EdgeS003G035082F01LogP5_exact : (q11EdgeS003G035082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F01LogP5 := by
  have hBridge1 : q11EdgeS003G035082F01LogP5 = N3.frac (81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001) (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049) := rfl
  have hBridge2 : q11EdgeS003G035082F01LogP4 = N3.frac (8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201) (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761) := rfl
  have hBridge3 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt4 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge8 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge10 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge9.trans hBridge8
  have hInt11 : (379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8462903159199743792896992662549049773360260679719019667342916940088621708575472024883201 : Int) * (9591352288158269260801 : Int) * (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 : Int) = (81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001 : Int) * 379798826115096018806788331227790089968075862440019481023293180785174005886994641305663407125237761 * 4414569968324391382238209 := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogP4 * (q11EdgeS003G035082F01LogY ^ 2)) = N3.frac (81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001) (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001 : Int) * 1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 = (81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001 : Int) * 1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 := rfl
  have hBridge19 : (q11EdgeS003G035082F01LogP4 * (q11EdgeS003G035082F01LogY ^ 2)) = q11EdgeS003G035082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 4 q11EdgeS003G035082F01LogP4 q11EdgeS003G035082F01LogP5 q11EdgeS003G035082F01LogP4_exact hBridge19
theorem q11EdgeS003G035082F01LogP6_exact : (q11EdgeS003G035082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F01LogP6 := by
  have hBridge1 : q11EdgeS003G035082F01LogP6 = N3.frac (778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801) (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241) := rfl
  have hBridge2 : q11EdgeS003G035082F01LogP5 = N3.frac (81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001) (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049) := rfl
  have hBridge3 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hInt4 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge8 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge10 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge9.trans hBridge8
  have hInt11 : (1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81170685580452308304253359795069435518982376662734139523134280329043705131202789787790644444211806900632704001 : Int) * (9591352288158269260801 : Int) * (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 : Int) = (778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801 : Int) * 1676648491772560462236736148744521663473488606757498316699341179025467275704137831466727827699705378145126946917271463810049 * 4414569968324391382238209 := rfl
  have hBridge15 : (q11EdgeS003G035082F01LogP5 * (q11EdgeS003G035082F01LogY ^ 2)) = N3.frac (778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801) (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801 : Int) * 7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 = (778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801 : Int) * 7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 := rfl
  have hBridge19 : (q11EdgeS003G035082F01LogP5 * (q11EdgeS003G035082F01LogY ^ 2)) = q11EdgeS003G035082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01LogY ^ 2) 5 q11EdgeS003G035082F01LogP5 q11EdgeS003G035082F01LogP6 q11EdgeS003G035082F01LogP5_exact hBridge19
def q11EdgeS003G035082F01LogPositive : QI := ⟨((2945918813885 : Rat) / 1099511627776), ((2945918813887 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082F01LogPositive_exact : logPos q11EdgeS003G035082F01LogArgument q11EdgeS003G035082F01LogK = q11EdgeS003G035082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082F01LogArgument q11EdgeS003G035082F01LogK q11EdgeS003G035082F01LogDown q11EdgeS003G035082F01LogUp q11EdgeS003G035082F01LogY q11EdgeS003G035082F01LogH0 q11EdgeS003G035082F01LogP6 q11EdgeS003G035082F01LogPositive
    q11EdgeS003G035082F01LogDown_exact q11EdgeS003G035082F01LogUp_exact q11EdgeS003G035082F01LogY_exact q11EdgeS003G035082F01LogH0_exact q11EdgeS003G035082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F01LogDown = N3.frac (1001576178177) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F01LogUp = N3.frac (500788089089) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082F01LogY = N3.frac (-97935449599) (2101087805953) := rfl
  have hBridge7 : q11EdgeS003G035082F01LogH0 = N3.frac (5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812) (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785) := rfl
  have hBridge8 : q11EdgeS003G035082F01LogP6 = N3.frac (778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801) (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1001576178177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001576178176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2101087805953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2101087805952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-97935449599 : Int) * 1 < (0 : Int) * 2101087805953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97935449598 rfl
  have hBridge16 : q11EdgeS003G035082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082F01LogY) = N3.frac (97935449599) (2101087805953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-97935449599) (2101087805953))
  have hInt18 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-97935449599 : Int) * (5813799933197096797467833385677999770257122703061907807084916875866634170829975348375175765343792238263789133951851327133288812 : Int) * (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 : Int) = (-569377110336293840341535307366797274943150019756478115017549491809541290283090206729209492709593215658010719994905395341203467602736586388 : Int) * 2101087805953 * 5809587023991922001650290755399767563935638022414731667363217185323244110314837586032211922979479135272864871068345622101819785 := rfl
  have hBridge22 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0) = N3.frac (-569377110336293840341535307366797274943150019756478115017549491809541290283090206729209492709593215658010719994905395341203467602736586388) (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-569377110336293840341535307366797274943150019756478115017549491809541290283090206729209492709593215658010719994905395341203467602736586388 : Int) * (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 : Int) = (-1138754220672587680683070614733594549886300039512956230035098983619082580566180413458418985419186431316021439989810790682406935205473172776 : Int) * 1 * 12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) = N3.frac (-1138754220672587680683070614733594549886300039512956230035098983619082580566180413458418985419186431316021439989810790682406935205473172776) (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15551583960180598804140528972288426470526451976948487779465002231844163653850560678234573681683182851819664691454393352785455347259058899784749018506640573020673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97935449599 : Int) * (778536640873446679734410439052674774542846418239850568009082294111119995248500080285446508314728019424126494328857793209444105164801 : Int) * (15551583960180598804140528972288426470526451976948487779465002231844163653850560678234573681683182851819664691454393352785455347259058899784749018506640573020673 : Int) = (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799 : Int) * 2101087805953 * 7401682079215530824828202787187729745705008996181201578153140119655409222566477029801579887939179780548784043126366229937748046721153098720445962241 := rfl
  have hBridge32 : ((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) = N3.frac (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799) (15551583960180598804140528972288426470526451976948487779465002231844163653850560678234573681683182851819664691454393352785455347259058899784749018506640573020673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2101087805953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-97935449599 : Int) * (-97935449599 : Int) * (4414569968324391382238209 : Int) = (9591352288158269260801 : Int) * 2101087805953 * 2101087805953 := rfl
  have hBridge37 : (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) = N3.frac (9591352288158269260801) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082F01LogY ^ 2) = (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogY) := pow_two q11EdgeS003G035082F01LogY
  have hBridge39 : (q11EdgeS003G035082F01LogY ^ 2) = N3.frac (9591352288158269260801) (4414569968324391382238209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4414569968324391382238209 - (9591352288158269260801 : Int) * 1) * (4414569968324391382238209 : Int) = (4404978616036233112977408 : Int) * 1 * 4414569968324391382238209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2)) = N3.frac (4404978616036233112977408) (4414569968324391382238209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15551583960180598804140528972288426470526451976948487779465002231844163653850560678234573681683182851819664691454393352785455347259058899784749018506640573020673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4414569968324391382238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15517795681487265610491125335275006304499097633285070746312310856096469523548185422278899824004477943377358910529995357128956328145915099477847643638802338021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4404978616036233112977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799 : Int) * 4414569968324391382238209 * (15517795681487265610491125335275006304499097633285070746312310856096469523548185422278899824004477943377358910529995357128956328145915099477847643638802338021376 : Int) = (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799 : Int) * 15551583960180598804140528972288426470526451976948487779465002231844163653850560678234573681683182851819664691454393352785455347259058899784749018506640573020673 * (4404978616036233112977408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))) = N3.frac (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799) (15517795681487265610491125335275006304499097633285070746312310856096469523548185422278899824004477943377358910529995357128956328145915099477847643638802338021376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15517795681487265610491125335275006304499097633285070746312310856096469523548185422278899824004477943377358910529995357128956328145915099477847643638802338021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799 : Int) * (7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 : Int) = (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799 : Int) * 1 * 15517795681487265610491125335275006304499097633285070746312310856096469523548185422278899824004477943377358910529995357128956328145915099477847643638802338021376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2)))) = N3.frac (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799) (7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G035082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G035082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G035082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((500788089089 : Int) * 1099511627776 - (1001576178177 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G035082F01LogUp - q11EdgeS003G035082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1001576178177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1001576178177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1001576178177 : Int) = (1 : Int) * 1099511627776 * (1001576178177 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082F01LogUp - q11EdgeS003G035082F01LogDown) / q11EdgeS003G035082F01LogDown) = N3.frac (1) (1001576178177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1138754220672587680683070614733594549886300039512956230035098983619082580566180413458418985419186431316021439989810790682406935205473172776 : Int) * 7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 - (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799 : Int) * 12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105) * (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) = (-836031331830625834918700092854915246986106201813322287855321005059781681546613295806873910979359701590536274743720946360740878860024238249691976766069179602783613 : Int) * 12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 * 7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) = N3.frac (-836031331830625834918700092854915246986106201813322287855321005059781681546613295806873910979359701590536274743720946360740878860024238249691976766069179602783613) (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-836031331830625834918700092854915246986106201813322287855321005059781681546613295806873910979359701590536274743720946360740878860024238249691976766069179602783613 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640) * (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 : Int) = (2289829004212904035047340751914067471504179503001470522477966428729804298526756200128478279168236748163934402878422284616626784979791645702044581019463059018214802195790973873427 : Int) * 8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) + ((q11EdgeS003G035082F01LogK : Rat) * L2.lo)) = N3.frac (2289829004212904035047340751914067471504179503001470522477966428729804298526756200128478279168236748163934402878422284616626784979791645702044581019463059018214802195790973873427) (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1138754220672587680683070614733594549886300039512956230035098983619082580566180413458418985419186431316021439989810790682406935205473172776 : Int) * 7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 + (76246335953236200640543248259822691688379623659526559596545000789162886800100599093142800048267580375704633289944411738101877612175023924364799 : Int) * 12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105) * (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) = (-836031331830625658789664040879291767331202721622904487698390351553429013527661472840605402746975796430668163245610278483037979088433123234354692641763914320097923 : Int) * 12206452453732206170042917448447416618315705342220572394005411412646239160833631599697959028036480838973205343929638530251405396434256180105 * 7758897840743632805245562667637503152249548816642535373156155428048234761774092711139449912002238971688679455264997678564478164072957549738923821819401169010688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) = N3.frac (-836031331830625658789664040879291767331202721622904487698390351553429013527661472840605402746975796430668163245610278483037979088433123234354692641763914320097923) (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1001576178177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-836031331830625658789664040879291767331202721622904487698390351553429013527661472840605402746975796430668163245610278483037979088433123234354692641763914320097923 : Int) * 1001576178177 + (1 : Int) * 8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640) * (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) = (-836031331821678234518481742657678754790187780549606931380863337759184120776413983473023547716769520590093932666696903050936393234561115923724626242593890069033603 : Int) * 8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 * 1001576178177 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) + ((q11EdgeS003G035082F01LogUp - q11EdgeS003G035082F01LogDown) / q11EdgeS003G035082F01LogDown)) = N3.frac (-836031331821678234518481742657678754790187780549606931380863337759184120776413983473023547716769520590093932666696903050936393234561115923724626242593890069033603) (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-836031331821678234518481742657678754790187780549606931380863337759184120776413983473023547716769520590093932666696903050936393234561115923724626242593890069033603 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640) * (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 : Int) = (2289829004213757344720274755574409885955411738031473175698891815428859595824632629725515900462447800994240131854717220544876733930443521350632307578290683664739597542700080452333 : Int) * 8961527006058895890058624881121316140848228883222128355995359519395711149849077081366064648362586012300424770831072318741972279504265969948457014201408350207344640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) + ((q11EdgeS003G035082F01LogUp - q11EdgeS003G035082F01LogDown) / q11EdgeS003G035082F01LogDown)) + ((q11EdgeS003G035082F01LogK : Rat) * L2.hi)) = N3.frac (2289829004213757344720274755574409885955411738031473175698891815428859595824632629725515900462447800994240131854717220544876733930443521350632307578290683664739597542700080452333) (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2945918813885 : Int) * 854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 ≤ (2289829004212904035047340751914067471504179503001470522477966428729804298526756200128478279168236748163934402878422284616626784979791645702044581019463059018214802195790973873427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 760730904312446072796461773797825700981480976753919217427283416164147278049417064418160094666309435324805339196121326371753078663255064150052576669298251271992739420008561508352 rfl
  have hInt115 : (2289829004212904035047340751914067471504179503001470522477966428729804298526756200128478279168236748163934402878422284616626784979791645702044581019463059018214802195790973873427 : Int) * 1099511627776 < ((2945918813885 : Int)+1) * 854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93906909833490501191367900076201183178391925469870794550423447181543558842622909924764466678083914542102235536761394455537673700356726502075358187250854392007260579991438491647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) + ((q11EdgeS003G035082F01LogK : Rat) * L2.lo))) = N3.frac (2945918813885) 1099511627776 := root129_rdn_cert (2945918813885 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2945918813887 : Int)-1) * 854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 < (2289829004213757344720274755574409885955411738031473175698891815428859595824632629725515900462447800994240131854717220544876733930443521350632307578290683664739597542700080452333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844316997651182033212462430732179323662433515068650479970125926242183895499275826784270036462100055922232884398965519264609216985870257729673239108763499033295124310815206801407 rfl
  have hInt119 : (2289829004213757344720274755574409885955411738031473175698891815428859595824632629725515900462447800994240131854717220544876733930443521350632307578290683664739597542700080452333 : Int) * 1099511627776 ≤ (2945918813887 : Int) * 854637814145936573987829673874026884159872902223790011977706863345690836892039974342924561344393349866907574732882720827290752363611790652127934856549105664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320816494754540775367243141847560497439387155139532007580937103506941392764147558654524882293293944674690333917201562681535377741532922454695747785606630704875689184793198592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) + ((q11EdgeS003G035082F01LogUp - q11EdgeS003G035082F01LogDown) / q11EdgeS003G035082F01LogDown)) + ((q11EdgeS003G035082F01LogK : Rat) * L2.hi))) = N3.frac (2945918813887) 1099511627776 := root129_rup_cert (2945918813887 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082F01LogPositive.lo = N3.frac (2945918813885) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G035082F01LogPositive.hi = N3.frac (2945918813887) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2945918813885 : Int) * 1099511627776 = (2945918813885 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) + ((q11EdgeS003G035082F01LogK : Rat) * L2.lo))) = q11EdgeS003G035082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2945918813887 : Int) * 1099511627776 = (2945918813887 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082F01LogY * q11EdgeS003G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F01LogY) * q11EdgeS003G035082F01LogP6) / ((1 : Rat) - (q11EdgeS003G035082F01LogY ^ 2))))) + ((q11EdgeS003G035082F01LogUp - q11EdgeS003G035082F01LogDown) / q11EdgeS003G035082F01LogDown)) + ((q11EdgeS003G035082F01LogK : Rat) * L2.hi))) = q11EdgeS003G035082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082F01LogValue : QI := ⟨((2945918813885 : Rat) / 1099511627776), ((2945918813887 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082F01LogValue_exact : logI q11EdgeS003G035082F01LogArgument = q11EdgeS003G035082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082F01LogArgument q11EdgeS003G035082F01LogK q11EdgeS003G035082F01LogPositive q11EdgeS003G035082F01LogValue q11EdgeS003G035082F01LogK_exact q11EdgeS003G035082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F01LogArgument = N3.frac (400946957414360280545295417172555584110662201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (400946957414360280545295417172555584110662201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400946957414360280545295417172555584110662200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F01LogPositive.lo = N3.frac (2945918813885) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G035082F01LogPositive.hi = N3.frac (2945918813887) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G035082F01LogValue.lo = N3.frac (2945918813885) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G035082F01LogValue.hi = N3.frac (2945918813887) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2945918813885 : Int) * 1099511627776 = (2945918813885 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G035082F01LogPositive.lo = q11EdgeS003G035082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2945918813887 : Int) * 1099511627776 = (2945918813887 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G035082F01LogPositive.hi = q11EdgeS003G035082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082F01AtanMagnitude : Rat := ((19862634118391146680149 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082F01AtanReduced : Rat := ((2534309233950000000000 : Rat) / 19862634118391146680149)
def q11EdgeS003G035082F01AtanRatio : Rat := ((-9725397182591146680149 : Rat) / 81984845707514586720596)
def q11EdgeS003G035082F01AtanDown : Rat := ((-130428827361 : Rat) / 1099511627776)
def q11EdgeS003G035082F01AtanUp : Rat := ((-4075900855 : Rat) / 34359738368)
def q11EdgeS003G035082F01AtanIndex : Nat := 1
theorem q11EdgeS003G035082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082F01AtanArgument = q11EdgeS003G035082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082F01AtanArgument = N3.frac (19862634118391146680149) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (19862634118391146680149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19862634118391146680149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082F01AtanMagnitude = N3.frac (19862634118391146680149) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19862634118391146680149 : Int) * 2534309233950000000000 = (19862634118391146680149 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082F01AtanArgument = q11EdgeS003G035082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082F01AtanMagnitude = q11EdgeS003G035082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G035082F01AtanMagnitude = N3.frac (19862634118391146680149) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (1 : Int) * 2534309233950000000000 < (19862634118391146680149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17328324884441146680148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2534309233950000000000 * (19862634118391146680149 : Int) = (2534309233950000000000 : Int) * 1 * (19862634118391146680149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082F01AtanMagnitude) = N3.frac (2534309233950000000000) (19862634118391146680149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082F01AtanReduced = N3.frac (2534309233950000000000) (19862634118391146680149) := rfl
  have hInt14 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2534309233950000000000 : Int) * 19862634118391146680149 = (2534309233950000000000 : Int) * 19862634118391146680149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082F01AtanMagnitude) = q11EdgeS003G035082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082F01AtanIndex_exact : atIdx q11EdgeS003G035082F01AtanReduced = q11EdgeS003G035082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G035082F01AtanReduced = N3.frac (2534309233950000000000) (19862634118391146680149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19862634118391146680149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19862634118391146680148 rfl
  have hInt12 : (1 : Int) * 19862634118391146680149 ≤ (2534309233950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411839753208853319851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19862634118391146680149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19862634118391146680148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2534309233950000000000 : Int) * 8 < (3 : Int) * 19862634118391146680149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39313428483573440040446 rfl
  have hBridge25 : q11EdgeS003G035082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082F01AtanIndex]
theorem q11EdgeS003G035082F01AtanRatio_exact : (q11EdgeS003G035082F01AtanReduced - (q11EdgeS003G035082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082F01AtanReduced * ((q11EdgeS003G035082F01AtanIndex : Rat) / 4)) = q11EdgeS003G035082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G035082F01AtanReduced = N3.frac (2534309233950000000000) (19862634118391146680149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79450536473564586720596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2534309233950000000000 : Int) * 4 - (1 : Int) * 19862634118391146680149) * (79450536473564586720596 : Int) = (-9725397182591146680149 : Int) * 19862634118391146680149 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082F01AtanReduced - ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9725397182591146680149) (79450536473564586720596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2534309233950000000000 : Int) * (1 : Int) * (19862634118391146680149 : Int) = (633577308487500000000 : Int) * 19862634118391146680149 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082F01AtanReduced * ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (633577308487500000000) (19862634118391146680149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19862634118391146680149 + (633577308487500000000 : Int) * 1) * (19862634118391146680149 : Int) = (20496211426878646680149 : Int) * 1 * 19862634118391146680149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082F01AtanReduced * ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20496211426878646680149) (19862634118391146680149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79450536473564586720596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19862634118391146680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81984845707514586720596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20496211426878646680149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9725397182591146680149 : Int) * 19862634118391146680149 * (81984845707514586720596 : Int) = (-9725397182591146680149 : Int) * 79450536473564586720596 * (20496211426878646680149 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F01AtanReduced - ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F01AtanReduced * ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9725397182591146680149) (81984845707514586720596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082F01AtanRatio = N3.frac (-9725397182591146680149) (81984845707514586720596) := rfl
  have hInt35 : (81984845707514586720596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (81984845707514586720596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9725397182591146680149 : Int) * 81984845707514586720596 = (-9725397182591146680149 : Int) * 81984845707514586720596 := rfl
  have hBridge38 : ((q11EdgeS003G035082F01AtanReduced - ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F01AtanReduced * ((q11EdgeS003G035082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082F01AtanDown_exact : rdn q11EdgeS003G035082F01AtanRatio = q11EdgeS003G035082F01AtanDown := by
  have hBridge1 : q11EdgeS003G035082F01AtanRatio = N3.frac (-9725397182591146680149) (81984845707514586720596) := rfl
  have hInt2 : 0 < (81984845707514586720596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130428827361 : Int) * 81984845707514586720596 ≤ (-9725397182591146680149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4725955992873410808532 rfl
  have hInt4 : (-9725397182591146680149 : Int) * 1099511627776 < ((-130428827361 : Int)+1) * 81984845707514586720596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77258889714641175912063 rfl
  have hBridge5 : (rdn q11EdgeS003G035082F01AtanRatio) = N3.frac (-130428827361) 1099511627776 := root129_rdn_cert (-130428827361 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130428827361 : Int) * 1099511627776 = (-130428827361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082F01AtanRatio) = q11EdgeS003G035082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082F01AtanUp_exact : rup q11EdgeS003G035082F01AtanRatio = q11EdgeS003G035082F01AtanUp := by
  have hBridge1 : q11EdgeS003G035082F01AtanRatio = N3.frac (-9725397182591146680149) (81984845707514586720596) := rfl
  have hInt2 : 0 < (81984845707514586720596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130428827360 : Int)-1) * 81984845707514586720596 < (-9725397182591146680149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4725955992873410808531 rfl
  have hInt4 : (-9725397182591146680149 : Int) * 1099511627776 ≤ (-130428827360 : Int) * 81984845707514586720596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77258889714641175912064 rfl
  have hBridge5 : (rup q11EdgeS003G035082F01AtanRatio) = N3.frac (-130428827360) 1099511627776 := root129_rup_cert (-130428827360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F01AtanUp = N3.frac (-4075900855) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130428827360 : Int) * 34359738368 = (-4075900855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082F01AtanRatio) = q11EdgeS003G035082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082F01AtanH0 : Rat := ((141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G035082F01AtanH1 : Rat := ((116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G035082F01AtanH2 : Rat := ((19242082154609244483893458975567734783005856632185899959674356615904110011 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G035082F01AtanH3 : Rat := ((15902591450649094906884050068811591087350520883335 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G035082F01AtanH4 : Rat := ((13145078904700031041749047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F01AtanP1 : Rat := ((17011679006765542224321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082F01AtanP2 : Rat := ((289397222629227465207962251507070344283911041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082F01AtanP3 : Rat := ((4923132656817882785400785287584488497278327425572625772260430628161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082F01AtanP4 : Rat := ((83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082F01AtanP5 : Rat := ((1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082F01AtanP6 : Rat := ((24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082F01AtanH6_exact : hsum (-q11EdgeS003G035082F01AtanDown ^ 2) 6 0 = q11EdgeS003G035082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge8 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (-17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082F01AtanH5_exact : hsum (-q11EdgeS003G035082F01AtanDown ^ 2) 5 1 = q11EdgeS003G035082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge8 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (-17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17011679006765542224321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH6)) = q11EdgeS003G035082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F01AtanDown ^ 2) 5 0 q11EdgeS003G035082F01AtanH6 q11EdgeS003G035082F01AtanH5 q11EdgeS003G035082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_de3d14c4d9ca10fc : q11EdgeS003G035082F01AtanH4 = N3.frac (13145078904700031041749047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanH4_exact : hsum (-q11EdgeS003G035082F01AtanDown ^ 2) 4 2 = q11EdgeS003G035082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge8 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (-17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F01AtanH4 = N3.frac (13145078904700031041749047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de3d14c4d9ca10fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17011679006765542224321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17011679006765542224321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH5) = N3.frac (-17011679006765542224321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17011679006765542224321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13145078904700031041749047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH5)) = N3.frac (13145078904700031041749047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13145078904700031041749047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13145078904700031041749047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH5)) = q11EdgeS003G035082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F01AtanDown ^ 2) 4 1 q11EdgeS003G035082F01AtanH5 q11EdgeS003G035082F01AtanH4 q11EdgeS003G035082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9025bf811186ae6d : q11EdgeS003G035082F01AtanH3 = N3.frac (15902591450649094906884050068811591087350520883335) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanH3_exact : hsum (-q11EdgeS003G035082F01AtanDown ^ 2) 3 3 = q11EdgeS003G035082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge8 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (-17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F01AtanH3 = N3.frac (15902591450649094906884050068811591087350520883335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9025bf811186ae6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F01AtanH4 = N3.frac (13145078904700031041749047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de3d14c4d9ca10fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17011679006765542224321 : Int) * (13145078904700031041749047 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-24846651427262456193783298723931732694962441343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH4) = N3.frac (-24846651427262456193783298723931732694962441343) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-24846651427262456193783298723931732694962441343 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15902591450649094906884050068811591087350520883335 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH4)) = N3.frac (15902591450649094906884050068811591087350520883335) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15902591450649094906884050068811591087350520883335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15902591450649094906884050068811591087350520883335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH4)) = q11EdgeS003G035082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F01AtanDown ^ 2) 3 2 q11EdgeS003G035082F01AtanH4 q11EdgeS003G035082F01AtanH3 q11EdgeS003G035082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_721890b83387b825 : q11EdgeS003G035082F01AtanH2 = N3.frac (19242082154609244483893458975567734783005856632185899959674356615904110011) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanH2_exact : hsum (-q11EdgeS003G035082F01AtanDown ^ 2) 2 4 = q11EdgeS003G035082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge8 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (-17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F01AtanH2 = N3.frac (19242082154609244483893458975567734783005856632185899959674356615904110011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_721890b83387b825
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F01AtanH3 = N3.frac (15902591450649094906884050068811591087350520883335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9025bf811186ae6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17011679006765542224321 : Int) * (15902591450649094906884050068811591087350520883335 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-38647111590596628304562706520873778219293246689181715932662319662941505 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH3) = N3.frac (-38647111590596628304562706520873778219293246689181715932662319662941505) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-38647111590596628304562706520873778219293246689181715932662319662941505 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19242082154609244483893458975567734783005856632185899959674356615904110011 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH3)) = N3.frac (19242082154609244483893458975567734783005856632185899959674356615904110011) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19242082154609244483893458975567734783005856632185899959674356615904110011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19242082154609244483893458975567734783005856632185899959674356615904110011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH3)) = q11EdgeS003G035082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F01AtanDown ^ 2) 2 3 q11EdgeS003G035082F01AtanH3 q11EdgeS003G035082F01AtanH2 q11EdgeS003G035082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5ec9acf68a8a5f0 : q11EdgeS003G035082F01AtanH1 = N3.frac (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanH1_exact : hsum (-q11EdgeS003G035082F01AtanDown ^ 2) 1 5 = q11EdgeS003G035082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge8 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (-17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F01AtanH1 = N3.frac (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5ec9acf68a8a5f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F01AtanH2 = N3.frac (19242082154609244483893458975567734783005856632185899959674356615904110011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_721890b83387b825
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17011679006765542224321 : Int) * (19242082154609244483893458975567734783005856632185899959674356615904110011 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-327340125036023956893378642440176998981575382524384441989782122854835445149806943688266823777531 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH2) = N3.frac (-327340125036023956893378642440176998981575382524384441989782122854835445149806943688266823777531) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-327340125036023956893378642440176998981575382524384441989782122854835445149806943688266823777531 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH2)) = N3.frac (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH2)) = q11EdgeS003G035082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F01AtanDown ^ 2) 1 4 q11EdgeS003G035082F01AtanH2 q11EdgeS003G035082F01AtanH1 q11EdgeS003G035082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2c9ce272e0f4c915 : q11EdgeS003G035082F01AtanH0 = N3.frac (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanH0_exact : hsum (-q11EdgeS003G035082F01AtanDown ^ 2) 0 6 = q11EdgeS003G035082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge8 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (-17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F01AtanH0 = N3.frac (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c9ce272e0f4c915
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F01AtanH1 = N3.frac (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5ec9acf68a8a5f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17011679006765542224321 : Int) * (116497266600541982661046057912004835306204022582042749021117942061657578582485809420198114310179087 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-660604701524669537085742896323731155307874438340168415565191288472586920633477476880928110096072768730550613597945658309 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH1) = N3.frac (-660604701524669537085742896323731155307874438340168415565191288472586920633477476880928110096072768730550613597945658309) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-660604701524669537085742896323731155307874438340168415565191288472586920633477476880928110096072768730550613597945658309 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH1)) = N3.frac (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F01AtanDown ^ 2)) * q11EdgeS003G035082F01AtanH1)) = q11EdgeS003G035082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F01AtanDown ^ 2) 0 5 q11EdgeS003G035082F01AtanH1 q11EdgeS003G035082F01AtanH0 q11EdgeS003G035082F01AtanH1_exact hBridge33
theorem q11EdgeS003G035082F01AtanP0_exact : (q11EdgeS003G035082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4212c799dba56c2 : q11EdgeS003G035082F01AtanP1 = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanP1_exact : (q11EdgeS003G035082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G035082F01AtanP1 = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4212c799dba56c2
  have hBridge2 : q11EdgeS003G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge10 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17011679006765542224321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01AtanP0 * (q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17011679006765542224321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17011679006765542224321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F01AtanP0 * (q11EdgeS003G035082F01AtanDown ^ 2)) = q11EdgeS003G035082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01AtanDown ^ 2) 0 q11EdgeS003G035082F01AtanP0 q11EdgeS003G035082F01AtanP1 q11EdgeS003G035082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08493c16d3f19e50 : q11EdgeS003G035082F01AtanP2 = N3.frac (289397222629227465207962251507070344283911041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanP2_exact : (q11EdgeS003G035082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G035082F01AtanP2 = N3.frac (289397222629227465207962251507070344283911041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08493c16d3f19e50
  have hBridge2 : q11EdgeS003G035082F01AtanP1 = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4212c799dba56c2
  have hBridge3 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge10 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17011679006765542224321 : Int) * (17011679006765542224321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (289397222629227465207962251507070344283911041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01AtanP1 * (q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (289397222629227465207962251507070344283911041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (289397222629227465207962251507070344283911041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (289397222629227465207962251507070344283911041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F01AtanP1 * (q11EdgeS003G035082F01AtanDown ^ 2)) = q11EdgeS003G035082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01AtanDown ^ 2) 1 q11EdgeS003G035082F01AtanP1 q11EdgeS003G035082F01AtanP2 q11EdgeS003G035082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c2e5404bc4e1fc06 : q11EdgeS003G035082F01AtanP3 = N3.frac (4923132656817882785400785287584488497278327425572625772260430628161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanP3_exact : (q11EdgeS003G035082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G035082F01AtanP3 = N3.frac (4923132656817882785400785287584488497278327425572625772260430628161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2e5404bc4e1fc06
  have hBridge2 : q11EdgeS003G035082F01AtanP2 = N3.frac (289397222629227465207962251507070344283911041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08493c16d3f19e50
  have hBridge3 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge10 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (289397222629227465207962251507070344283911041 : Int) * (17011679006765542224321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4923132656817882785400785287584488497278327425572625772260430628161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01AtanP2 * (q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (4923132656817882785400785287584488497278327425572625772260430628161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4923132656817882785400785287584488497278327425572625772260430628161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4923132656817882785400785287584488497278327425572625772260430628161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F01AtanP2 * (q11EdgeS003G035082F01AtanDown ^ 2)) = q11EdgeS003G035082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01AtanDown ^ 2) 2 q11EdgeS003G035082F01AtanP2 q11EdgeS003G035082F01AtanP3 q11EdgeS003G035082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_615defa7eef4cbe6 : q11EdgeS003G035082F01AtanP4 = N3.frac (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanP4_exact : (q11EdgeS003G035082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G035082F01AtanP4 = N3.frac (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_615defa7eef4cbe6
  have hBridge2 : q11EdgeS003G035082F01AtanP3 = N3.frac (4923132656817882785400785287584488497278327425572625772260430628161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2e5404bc4e1fc06
  have hBridge3 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge10 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4923132656817882785400785287584488497278327425572625772260430628161 : Int) * (17011679006765542224321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01AtanP3 * (q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F01AtanP3 * (q11EdgeS003G035082F01AtanDown ^ 2)) = q11EdgeS003G035082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01AtanDown ^ 2) 3 q11EdgeS003G035082F01AtanP3 q11EdgeS003G035082F01AtanP4 q11EdgeS003G035082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c30aa9d9f80b0c6 : q11EdgeS003G035082F01AtanP5 = N3.frac (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanP5_exact : (q11EdgeS003G035082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G035082F01AtanP5 = N3.frac (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c30aa9d9f80b0c6
  have hBridge2 : q11EdgeS003G035082F01AtanP4 = N3.frac (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_615defa7eef4cbe6
  have hBridge3 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge10 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83750752465510645270499058706060287694915771793831354910256710392430656531141687201703681 : Int) * (17011679006765542224321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01AtanP4 * (q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F01AtanP4 * (q11EdgeS003G035082F01AtanDown ^ 2)) = q11EdgeS003G035082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01AtanDown ^ 2) 4 q11EdgeS003G035082F01AtanP4 q11EdgeS003G035082F01AtanP5 q11EdgeS003G035082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2fae35a9bde93a4d : q11EdgeS003G035082F01AtanP6 = N3.frac (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanP6_exact : (q11EdgeS003G035082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G035082F01AtanP6 = N3.frac (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fae35a9bde93a4d
  have hBridge2 : q11EdgeS003G035082F01AtanP5 = N3.frac (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c30aa9d9f80b0c6
  have hBridge3 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130428827361 : Int) * (-130428827361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17011679006765542224321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F01AtanDown ^ 2) = (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanDown) := pow_two q11EdgeS003G035082F01AtanDown
  have hBridge10 : (q11EdgeS003G035082F01AtanDown ^ 2) = N3.frac (17011679006765542224321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1424740917518344920548666522350129169273492920728098826413143181918285728432557506983241970726622140133473425601 : Int) * (17011679006765542224321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F01AtanP5 * (q11EdgeS003G035082F01AtanDown ^ 2)) = N3.frac (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F01AtanP5 * (q11EdgeS003G035082F01AtanDown ^ 2)) = q11EdgeS003G035082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F01AtanDown ^ 2) 5 q11EdgeS003G035082F01AtanP5 q11EdgeS003G035082F01AtanP6 q11EdgeS003G035082F01AtanP5_exact hBridge19
def q11EdgeS003G035082F01AtanSeries : QI := ⟨((-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583 : Rat) / (715 * 2 ^ 520)), ((-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G035082F01AtanShifted : QI := ⟨((29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673 : Rat) / (68187713623046875 * 2 ^ 520)), ((29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G035082F01AtanPositive : QI := ⟨((337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129 : Rat) / (68187713623046875 * 2 ^ 520)), ((337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G035082F01AtanValue : QI := ⟨((1587574092393 : Rat) / 1099511627776), ((1587574092395 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_65290a9e21f99f0e : q11EdgeS003G035082F01AtanSeries.lo = N3.frac (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b6dd80962405699 : q11EdgeS003G035082F01AtanSeries.hi = N3.frac (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanSeries_exact : atser q11EdgeS003G035082F01AtanRatio = q11EdgeS003G035082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082F01AtanRatio q11EdgeS003G035082F01AtanDown q11EdgeS003G035082F01AtanUp q11EdgeS003G035082F01AtanH0 q11EdgeS003G035082F01AtanP6 q11EdgeS003G035082F01AtanSeries
    q11EdgeS003G035082F01AtanDown_exact q11EdgeS003G035082F01AtanUp_exact q11EdgeS003G035082F01AtanH0_exact q11EdgeS003G035082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F01AtanDown = N3.frac (-130428827361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F01AtanUp = N3.frac (-4075900855) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G035082F01AtanH0 = N3.frac (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c9ce272e0f4c915
  have hBridge7 : q11EdgeS003G035082F01AtanP6 = N3.frac (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fae35a9bde93a4d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-130428827361 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130428827360 rfl
  have hBridge11 : q11EdgeS003G035082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-130428827361 : Int) * (141363138593255302893989811563841921932825944167267124790121073321263032290292788227749566320311507960244123844903166477371 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-18437828398788812300157960816953259465670994510654308726421544830507038929061966511900481335134529699488258080381578640239264672147931 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanH0) = N3.frac (-18437828398788812300157960816953259465670994510654308726421544830507038929061966511900481335134529699488258080381578640239264672147931) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G035082F01AtanDown) = N3.frac (130428827361) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-130428827361) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (130428827361 : Int) * (24237235156626705235842624445358040359568485336447114737704941852729167431480335832642005653958841975345221793924099242668333046241921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3161234159951624332327952453148762223891428338403720729230676658266156065609812518981966343956983706201782151735981058859418855869938743950000481 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G035082F01AtanDown) * q11EdgeS003G035082F01AtanP6) = N3.frac (3161234159951624332327952453148762223891428338403720729230676658266156065609812518981966343956983706201782151735981058859418855869938743950000481) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3161234159951624332327952453148762223891428338403720729230676658266156065609812518981966343956983706201782151735981058859418855869938743950000481 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3161234159951624332327952453148762223891428338403720729230676658266156065609812518981966343956983706201782151735981058859418855869938743950000481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G035082F01AtanDown) * q11EdgeS003G035082F01AtanP6) / (13 : Rat)) = N3.frac (3161234159951624332327952453148762223891428338403720729230676658266156065609812518981966343956983706201782151735981058859418855869938743950000481) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-18437828398788812300157960816953259465670994510654308726421544830507038929061966511900481335134529699488258080381578640239264672147931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3161234159951624332327952453148762223891428338403720729230676658266156065609812518981966343956983706201782151735981058859418855869938743950000481 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanH0) - (((-q11EdgeS003G035082F01AtanDown) * q11EdgeS003G035082F01AtanP6) / (13 : Rat))) = N3.frac (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-18437828398788812300157960816953259465670994510654308726421544830507038929061966511900481335134529699488258080381578640239264672147931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3161234159951624332327952453148762223891428338403720729230676658266156065609812518981966343956983706201782151735981058859418855869938743950000481 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-289769568515781592132858845345581436247623378179326194367503703155974191201533569734323092023214538746231864725505256366013073732599356729793976240033257157673 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanH0) + (((-q11EdgeS003G035082F01AtanDown) * q11EdgeS003G035082F01AtanP6) / (13 : Rat))) = N3.frac (-289769568515781592132858845345581436247623378179326194367503703155974191201533569734323092023214538746231864725505256366013073732599356729793976240033257157673) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-4075900855 : Int) * 1099511627776 - (-130428827361 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G035082F01AtanUp - q11EdgeS003G035082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-289769568515781592132858845345581436247623378179326194367503703155974191201533569734323092023214538746231864725505256366013073732599356729793976240033257157673 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanH0) + (((-q11EdgeS003G035082F01AtanDown) * q11EdgeS003G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F01AtanUp - q11EdgeS003G035082F01AtanDown)) = N3.frac (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G035082F01AtanSeries.lo = N3.frac (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65290a9e21f99f0e
  have hBridge53 : q11EdgeS003G035082F01AtanSeries.hi = N3.frac (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6dd80962405699
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanH0) - (((-q11EdgeS003G035082F01AtanDown) * q11EdgeS003G035082F01AtanP6) / (13 : Rat))) = q11EdgeS003G035082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G035082F01AtanDown * q11EdgeS003G035082F01AtanH0) + (((-q11EdgeS003G035082F01AtanDown) * q11EdgeS003G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F01AtanUp - q11EdgeS003G035082F01AtanDown)) = q11EdgeS003G035082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a0c1c0349276357f : q11EdgeS003G035082F01AtanShifted.lo = N3.frac (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34a8ba71d9ad6cf6 : q11EdgeS003G035082F01AtanShifted.hi = N3.frac (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanShifted_exact : atanS q11EdgeS003G035082F01AtanReduced = q11EdgeS003G035082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082F01AtanReduced q11EdgeS003G035082F01AtanRatio q11EdgeS003G035082F01AtanIndex q11EdgeS003G035082F01AtanSeries q11EdgeS003G035082F01AtanShifted
    q11EdgeS003G035082F01AtanIndex_exact q11EdgeS003G035082F01AtanRatio_exact q11EdgeS003G035082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082F01AtanSeries.lo = N3.frac (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65290a9e21f99f0e
  have hBridge9 : q11EdgeS003G035082F01AtanSeries.hi = N3.frac (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6dd80962405699
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-289769568516129327890453524022137511017469742023954251484728112436189565633942846901540171400302555044067132933187452402704031649073892803939669501867757210583 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082F01AtanSeries.lo) = N3.frac (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-289769568513549541919382910900143594228321264270715946695498248783109893975401428941066959604828519882541467966125980110261267997229111427183285116039259681833 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082F01AtanSeries.hi) = N3.frac (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082F01AtanShifted.lo = N3.frac (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0c1c0349276357f
  have hBridge21 : q11EdgeS003G035082F01AtanShifted.hi = N3.frac (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34a8ba71d9ad6cf6
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082F01AtanSeries.lo) = q11EdgeS003G035082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082F01AtanSeries.hi) = q11EdgeS003G035082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8fb8e9409e36c244 : q11EdgeS003G035082F01AtanPositive.lo = N3.frac (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc3f0fb2e1b76a98 : q11EdgeS003G035082F01AtanPositive.hi = N3.frac (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F01AtanPositive_exact : atanP q11EdgeS003G035082F01AtanMagnitude = q11EdgeS003G035082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082F01AtanMagnitude q11EdgeS003G035082F01AtanReduced q11EdgeS003G035082F01AtanShifted q11EdgeS003G035082F01AtanPositive
    q11EdgeS003G035082F01AtanReduced_exact q11EdgeS003G035082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F01AtanMagnitude = N3.frac (19862634118391146680149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (1 : Int) * 2534309233950000000000 < (19862634118391146680149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17328324884441146680148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082F01AtanShifted.lo = N3.frac (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0c1c0349276357f
  have hBridge24 : q11EdgeS003G035082F01AtanShifted.hi = N3.frac (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34a8ba71d9ad6cf6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (29702046616782407305138734461446864696843592363213744648825641514638292856651964477887283683764526067378750129148600276192795069866678733943555454578811197015577859437297191 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F01AtanShifted.hi) = N3.frac (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (29702046616536379742427119523761155436345494292632165350846524131379269664603084918008850916697250138996516022118264630588515502673676968668274825683214222730834509386547673 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F01AtanShifted.lo) = N3.frac (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082F01AtanPositive.lo = N3.frac (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fb8e9409e36c244
  have hBridge46 : q11EdgeS003G035082F01AtanPositive.hi = N3.frac (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc3f0fb2e1b76a98
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F01AtanShifted.hi) = q11EdgeS003G035082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F01AtanShifted.lo) = q11EdgeS003G035082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082F01AtanValue_exact : atanI q11EdgeS003G035082F01AtanArgument = q11EdgeS003G035082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082F01AtanArgument q11EdgeS003G035082F01AtanMagnitude q11EdgeS003G035082F01AtanPositive q11EdgeS003G035082F01AtanValue
    q11EdgeS003G035082F01AtanMagnitude_exact q11EdgeS003G035082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F01AtanArgument = N3.frac (19862634118391146680149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (19862634118391146680149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19862634118391146680149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F01AtanPositive.lo = N3.frac (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fb8e9409e36c244
  have hBridge10 : q11EdgeS003G035082F01AtanPositive.hi = N3.frac (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc3f0fb2e1b76a98
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1587574092393 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162676774068561445511960993338784745855378948807825627674969015499910979266927674966563356700655363128150774008174505971607279188465489761022180360196648890046939637538095104 rfl
  have hInt13 : (337938794311161988408717910425305491762353753889673978492250268432546106416121077627011223422582892210187548696214147254128303588224306907439044100637299027484182771231687129 : Int) * 1099511627776 < ((1587574092393 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71370654396012698193982069984388593528110957484253504773086317318962587176006555707590454900646784108137623906946039105551754654565315842290809362443735109953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS003G035082F01AtanPositive.lo) = N3.frac (1587574092393) 1099511627776 := root129_rdn_cert (1587574092393 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1587574092395 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199139512845486307641903090802766445807317047074322572384168081477252532029889064758371477728290673458005312347928627411789359444137525261779370703691274368465351245134036991 rfl
  have hInt17 : (337938794311408015972599762505314071741381567276871424487146835347265525270410233850984024021864839291940551861250993635914025144992911398100119898748050029785491069895638567 : Int) * 1099511627776 ≤ (1587574092395 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34907915619087836064039972520406893576172859217756560063887251341621034413045165915782333873011473778283085567191917665369674398893280341533619018949109631534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS003G035082F01AtanPositive.hi) = N3.frac (1587574092395) 1099511627776 := root129_rup_cert (1587574092395 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082F01AtanValue.lo = N3.frac (1587574092393) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082F01AtanValue.hi = N3.frac (1587574092395) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587574092393 : Int) * 1099511627776 = (1587574092393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082F01AtanPositive.lo) = q11EdgeS003G035082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587574092395 : Int) * 1099511627776 = (1587574092395 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082F01AtanPositive.hi) = q11EdgeS003G035082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082F01 : EV := ⟨⟨((545336909725 : Rat) / 274877906944), ((2181347638905 : Rat) / 1099511627776)⟩, ⟨((2945918813885 : Rat) / 2199023255552), ((2945918813887 : Rat) / 2199023255552)⟩, ⟨((1587574092393 : Rat) / 1099511627776), ((1587574092395 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082F01AtU_exact : edge q11EdgeS003G035082F01U q11EdgeS003G035082Y = q11EdgeS003G035082F01 := by
  refine q11Edge082_exact q11EdgeS003G035082F01U q11EdgeS003G035082Y q11EdgeS003G035082F01LogArgument q11EdgeS003G035082F01AtanArgument q11EdgeS003G035082F01LogValue q11EdgeS003G035082F01AtanValue q11EdgeS003G035082F01
    q11EdgeS003G035082F01LogArgument_exact q11EdgeS003G035082F01AtanArgument_exact q11EdgeS003G035082F01LogValue_exact q11EdgeS003G035082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F01U = N3.frac (19862634118391146680149) (5244950450726883005000) := rfl
  have hBridge5 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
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
  have hInt17 : 0 < (5244950450726883005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5244950450726883004999 rfl
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (19862634118391146680149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19862634118391146680149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082F01LogValue.lo = N3.frac (2945918813885) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G035082F01LogValue.hi = N3.frac (2945918813887) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2945918813885 : Int) * (2199023255552 : Int) = (2945918813885 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.lo) = N3.frac (2945918813885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2945918813887 : Int) * (2199023255552 : Int) = (2945918813887 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.hi) = N3.frac (2945918813887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082F01AtanValue.lo = N3.frac (1587574092393) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082F01AtanValue.hi = N3.frac (1587574092395) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2945918813885 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (746895558333 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.lo) - (1 : Rat)) = N3.frac (746895558333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19862634118391146680149 : Int) * (746895558333 : Int) * (11533768015366360030460520693760000 : Int) = (14835313199819850723353986722631617 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.lo) - (1 : Rat))) = N3.frac (14835313199819850723353986722631617) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1587574092393 : Int) * (9010756262004968773797281792 : Int) = (6286568253017766175534921875 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.lo) = N3.frac (6286568253017766175534921875) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14835313199819850723353986722631617 : Int) * 9010756262004968773797281792 + (6286568253017766175534921875 : Int) * 11533768015366360030460520693760000) * (11533768015366360030460520693760000 : Int) = (22882120563682591428038686722631617 : Int) * 11533768015366360030460520693760000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.lo)) = N3.frac (22882120563682591428038686722631617) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2945918813887 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (746895558335 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.hi) - (1 : Rat)) = N3.frac (746895558335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19862634118391146680149 : Int) * (746895558335 : Int) * (2306753603073272006092104138752000 : Int) = (2967062639971915198318153803198383 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.hi) - (1 : Rat))) = N3.frac (2967062639971915198318153803198383) (2306753603073272006092104138752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1587574092395 : Int) * (9010756262004968773797281792 : Int) = (6286568253025685891891015625 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.hi) = N3.frac (6286568253025685891891015625) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2967062639971915198318153803198383 : Int) * 9010756262004968773797281792 + (6286568253025685891891015625 : Int) * 2306753603073272006092104138752000) * (2306753603073272006092104138752000 : Int) = (4576424112746490786642253803198383 : Int) * 2306753603073272006092104138752000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.hi)) = N3.frac (4576424112746490786642253803198383) (2306753603073272006092104138752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11533768015366360030460520693760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2181347638900 : Int) * 11533768015366360030460520693760000 ≤ (22882120563682591428038686722631617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1580399104371910504041862808993792 rfl
  have hInt80 : (22882120563682591428038686722631617 : Int) * 1099511627776 < ((2181347638900 : Int)+1) * 11533768015366360030460520693760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9953368910994449526418657884766207 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.lo))) = N3.frac (2181347638900) 1099511627776 := root129_rdn_cert (2181347638900 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2306753603073272006092104138752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2181347638905 : Int)-1) * 2306753603073272006092104138752000 < (4576424112746490786642253803198383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053946254040329512019238173278207 rfl
  have hInt84 : (4576424112746490786642253803198383 : Int) * 1099511627776 ≤ (2181347638905 : Int) * 2306753603073272006092104138752000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252807349032942494072865965473792 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.hi))) = N3.frac (2181347638905) 1099511627776 := root129_rup_cert (2181347638905 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082F01.g.lo = N3.frac (545336909725) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2181347638900 : Int) * 274877906944 = (545336909725 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.lo))) = q11EdgeS003G035082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082F01.g.hi = N3.frac (2181347638905) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2181347638905 : Int) * 1099511627776 = (2181347638905 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F01AtanValue.hi))) = q11EdgeS003G035082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082F01.l.lo = N3.frac (2945918813885) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2945918813885 : Int) * 2199023255552 = (2945918813885 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.lo) = q11EdgeS003G035082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082F01.l.hi = N3.frac (2945918813887) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2945918813887 : Int) * 2199023255552 = (2945918813887 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F01LogValue.hi) = q11EdgeS003G035082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082F01.a.lo = N3.frac (1587574092393) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1587574092393 : Int) * 1099511627776 = (1587574092393 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082F01AtanValue.lo = q11EdgeS003G035082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082F01.a.hi = N3.frac (1587574092395) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1587574092395 : Int) * 1099511627776 = (1587574092395 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082F01AtanValue.hi = q11EdgeS003G035082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082F01_exact : edge (q11EdgeS003G035082X + frequencyEdge 1) q11EdgeS003G035082Y = q11EdgeS003G035082F01 := by
  rw [q11EdgeS003G035082F01U_exact]
  exact q11EdgeS003G035082F01AtU_exact

end Li2Lean.P0.Q11Data
end
