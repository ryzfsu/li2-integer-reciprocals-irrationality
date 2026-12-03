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
def q11EdgeS003G035082E2U : Rat := ((1505307540847056162649 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082E2LogArgument : Rat := ((8688674085815247490198016289601649142697201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082E2AtanArgument : Rat := ((1505307540847056162649 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082E2U_exact : q11EdgeS003G035082X - 2 = q11EdgeS003G035082E2U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 1 - (2 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (1505307540847056162649 : Int) * 5244950450726883005000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082X - (2 : Rat)) = N3.frac (1505307540847056162649) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082E2U = N3.frac (1505307540847056162649) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1505307540847056162649 : Int) * 5244950450726883005000 = (1505307540847056162649 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X - (2 : Rat)) = q11EdgeS003G035082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082E2LogArgument_exact : q11EdgeS003G035082E2U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082E2LogArgument := by
  have hBridge1 : q11EdgeS003G035082E2U = N3.frac (1505307540847056162649) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1505307540847056162649 : Int) * (1505307540847056162649 : Int) * (27509505230580133188872563402957830025000000 : Int) = (2265950792531011657595516289601649142697201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082E2U * q11EdgeS003G035082E2U) = N3.frac (2265950792531011657595516289601649142697201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2U ^ 2) = (q11EdgeS003G035082E2U * q11EdgeS003G035082E2U) := pow_two q11EdgeS003G035082E2U
  have hBridge8 : (q11EdgeS003G035082E2U ^ 2) = N3.frac (2265950792531011657595516289601649142697201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2265950792531011657595516289601649142697201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (8688674085815247490198016289601649142697201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082E2U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (8688674085815247490198016289601649142697201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082E2LogArgument = N3.frac (8688674085815247490198016289601649142697201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8688674085815247490198016289601649142697201 : Int) * 27509505230580133188872563402957830025000000 = (8688674085815247490198016289601649142697201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082E2U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082E2AtanArgument_exact : q11EdgeS003G035082E2U / q11EdgeS003G035082Y = q11EdgeS003G035082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G035082E2U = N3.frac (1505307540847056162649) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1505307540847056162649 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (1505307540847056162649 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082E2U / q11EdgeS003G035082Y) = N3.frac (1505307540847056162649) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082E2AtanArgument = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1505307540847056162649 : Int) * 2534309233950000000000 = (1505307540847056162649 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082E2U / q11EdgeS003G035082Y) = q11EdgeS003G035082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082E2LogK : Int := -2
def q11EdgeS003G035082E2LogDown : Rat := ((1389090513585 : Rat) / 1099511627776)
def q11EdgeS003G035082E2LogUp : Rat := ((694545256793 : Rat) / 549755813888)
def q11EdgeS003G035082E2LogY : Rat := ((289578885809 : Rat) / 2488602141361)
theorem q11EdgeS003G035082E2LogK_exact : logRed q11EdgeS003G035082E2LogArgument = q11EdgeS003G035082E2LogK := by
  have hBridge1 : q11EdgeS003G035082E2LogArgument = N3.frac (8688674085815247490198016289601649142697201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7657126957261020420561466635969418297142801 : Int) * 8688674085815247490198016289601649142697201 + (-2418447006142253430452926649661209958708520 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082E2LogArgument.num = (8688674085815247490198016289601649142697201 : Int) ∧ q11EdgeS003G035082E2LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (7657126957261020420561466635969418297142801) (-2418447006142253430452926649661209958708520) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8688674085815247490198016289601649142697201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8688674085815247490198016289601649142697201 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8688674085815247490198016289601649142697201 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8688674085815247490198016289601649142697201 : Int) * 4 * (6877376307645033297218140850739457506250000 : Int) = (8688674085815247490198016289601649142697201 : Int) * 27509505230580133188872563402957830025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G035082E2LogArgument / pow2z (-2 : Int)) = N3.frac (8688674085815247490198016289601649142697201) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (6877376307645033297218140850739457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6877376307645033297218140850739457506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (8688674085815247490198016289601649142697201 : Int) * 3 ≤ (4 : Int) * 6877376307645033297218140850739457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443482973134390718278514534152882596908397 rfl
  have hBridge43 : (q11EdgeS003G035082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6877376307645033297218140850739457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6877376307645033297218140850739457506249999 rfl
  have hInt46 : (2 : Int) * 6877376307645033297218140850739457506250000 ≤ (8688674085815247490198016289601649142697201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12311269642155675876157767167326032415591603 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G035082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8688674085815247490198016289601649142697201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G035082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G035082E2LogDown_exact : rdn (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK) = q11EdgeS003G035082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G035082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G035082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G035082E2LogArgument = N3.frac (8688674085815247490198016289601649142697201) (27509505230580133188872563402957830025000000) := rfl
  have hInt11 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8688674085815247490198016289601649142697201 : Int) * 4 * (6877376307645033297218140850739457506250000 : Int) = (8688674085815247490198016289601649142697201 : Int) * 27509505230580133188872563402957830025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK) = N3.frac (8688674085815247490198016289601649142697201) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6877376307645033297218140850739457506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1389090513585 : Int) * 6877376307645033297218140850739457506250000 ≤ (8688674085815247490198016289601649142697201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5921215240746269013531217119938527182804976 rfl
  have hInt19 : (8688674085815247490198016289601649142697201 : Int) * 1099511627776 < ((1389090513585 : Int)+1) * 6877376307645033297218140850739457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956161066898764283686923730800930323445023 rfl
  have hBridge20 : (rdn (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK)) = N3.frac (1389090513585) 1099511627776 := root129_rdn_cert (1389090513585 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G035082E2LogDown = N3.frac (1389090513585) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1389090513585 : Int) * 1099511627776 = (1389090513585 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK)) = q11EdgeS003G035082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G035082E2LogUp_exact : rup (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK) = q11EdgeS003G035082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G035082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G035082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G035082E2LogArgument = N3.frac (8688674085815247490198016289601649142697201) (27509505230580133188872563402957830025000000) := rfl
  have hInt18 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8688674085815247490198016289601649142697201 : Int) * 4 * (6877376307645033297218140850739457506250000 : Int) = (8688674085815247490198016289601649142697201 : Int) * 27509505230580133188872563402957830025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK) = N3.frac (8688674085815247490198016289601649142697201) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6877376307645033297218140850739457506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1389090513586 : Int)-1) * 6877376307645033297218140850739457506250000 < (8688674085815247490198016289601649142697201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5921215240746269013531217119938527182804975 rfl
  have hInt26 : (8688674085815247490198016289601649142697201 : Int) * 1099511627776 ≤ (1389090513586 : Int) * 6877376307645033297218140850739457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956161066898764283686923730800930323445024 rfl
  have hBridge27 : (rup (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK)) = N3.frac (1389090513586) 1099511627776 := root129_rup_cert (1389090513586 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G035082E2LogUp = N3.frac (694545256793) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1389090513586 : Int) * 549755813888 = (694545256793 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G035082E2LogArgument / pow2z q11EdgeS003G035082E2LogK)) = q11EdgeS003G035082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G035082E2LogY_exact : logCoordinate q11EdgeS003G035082E2LogDown = q11EdgeS003G035082E2LogY := by
  have hBridge1 : q11EdgeS003G035082E2LogDown = N3.frac (1389090513585) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1389090513585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (289578885809 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082E2LogDown - (1 : Rat)) = N3.frac (289578885809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1389090513585 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2488602141361 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082E2LogDown + (1 : Rat)) = N3.frac (2488602141361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289578885809 : Int) * 1099511627776 * (2488602141361 : Int) = (289578885809 : Int) * 1099511627776 * (2488602141361 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082E2LogDown - (1 : Rat)) / (q11EdgeS003G035082E2LogDown + (1 : Rat))) = N3.frac (289578885809) (2488602141361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082E2LogDown = ((q11EdgeS003G035082E2LogDown - (1 : Rat)) / (q11EdgeS003G035082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082E2LogDown = N3.frac (289578885809) (2488602141361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt23 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (289578885809 : Int) * 2488602141361 = (289578885809 : Int) * 2488602141361 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082E2LogDown = q11EdgeS003G035082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082E2LogH0 : Rat := ((4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924 : Rat) / 4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495)
def q11EdgeS003G035082E2LogH1 : Rat := ((244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109 : Rat) / 728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095)
def q11EdgeS003G035082E2LogH2 : Rat := ((23746106864607462961494148957432087125135701299036705258486635284660995832224 : Rat) / 117581236192693221769041814719295427436085426100267768428829339022892627519695)
def q11EdgeS003G035082E2LogH3 : Rat := ((548225088043474421669427260270593804274113524691097 : Rat) / 3797144080701333491434235893606282821712508330257059)
def q11EdgeS003G035082E2LogH4 : Rat := ((68879250177809537650515860 : Rat) / 613120921180668908066299779)
def q11EdgeS003G035082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082E2LogP1 : Rat := ((83855931106381861584481 : Rat) / 6193140617986554626932321)
def q11EdgeS003G035082E2LogP2 : Rat := ((7031817181718261100676679287801674339900039361 : Rat) / 38354990714154883751860968622285685067803114447041)
def q11EdgeS003G035082E2LogP3 : Rat := ((589659577142838766411255003428790813452231149561423252055545726756641 : Rat) / 237537850894329740947559221655142277648657426465187410967331998026045712161)
def q11EdgeS003G035082E2LogP4 : Rat := ((49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321 : Rat) / 1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681)
def q11EdgeS003G035082E2LogP5 : Rat := ((4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401 : Rat) / 9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601)
def q11EdgeS003G035082E2LogP6 : Rat := ((347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881 : Rat) / 56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921)
theorem q11EdgeS003G035082E2LogH6_exact : hsum (q11EdgeS003G035082E2LogY ^ 2) 6 0 = q11EdgeS003G035082E2LogH6 := by
  have hBridge1 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt2 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge6 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge8 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082E2LogH5_exact : hsum (q11EdgeS003G035082E2LogY ^ 2) 5 1 = q11EdgeS003G035082E2LogH5 := by
  have hBridge1 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt2 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge6 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge8 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83855931106381861584481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6193140617986554626932321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH6)) = q11EdgeS003G035082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 5 0 q11EdgeS003G035082E2LogH6 q11EdgeS003G035082E2LogH5 q11EdgeS003G035082E2LogH6_exact hBridge32
theorem q11EdgeS003G035082E2LogH4_exact : hsum (q11EdgeS003G035082E2LogY ^ 2) 4 2 = q11EdgeS003G035082E2LogH4 := by
  have hBridge1 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt2 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge6 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge8 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E2LogH4 = N3.frac (68879250177809537650515860) (613120921180668908066299779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68124546797852100896255531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83855931106381861584481 : Int) * (1 : Int) * (68124546797852100896255531 : Int) = (83855931106381861584481 : Int) * 6193140617986554626932321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH5) = N3.frac (83855931106381861584481) (68124546797852100896255531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68124546797852100896255531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (613120921180668908066299779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68124546797852100896255531 + (83855931106381861584481 : Int) * 9) * (613120921180668908066299779 : Int) = (68879250177809537650515860 : Int) * 9 * 68124546797852100896255531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH5)) = N3.frac (68879250177809537650515860) (613120921180668908066299779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (613120921180668908066299779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (613120921180668908066299779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68879250177809537650515860 : Int) * 613120921180668908066299779 = (68879250177809537650515860 : Int) * 613120921180668908066299779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH5)) = q11EdgeS003G035082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 4 1 q11EdgeS003G035082E2LogH5 q11EdgeS003G035082E2LogH4 q11EdgeS003G035082E2LogH5_exact hBridge32
theorem q11EdgeS003G035082E2LogH3_exact : hsum (q11EdgeS003G035082E2LogY ^ 2) 3 3 = q11EdgeS003G035082E2LogH3 := by
  have hBridge1 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt2 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge6 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge8 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E2LogH3 = N3.frac (548225088043474421669427260270593804274113524691097) (3797144080701333491434235893606282821712508330257059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E2LogH4 = N3.frac (68879250177809537650515860) (613120921180668908066299779) := rfl
  have hInt19 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (613120921180668908066299779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3797144080701333491434235893606282821712508330257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83855931106381861584481 : Int) * (68879250177809537650515860 : Int) * (3797144080701333491434235893606282821712508330257059 : Int) = (5775933657569637178822132612553401172326620368660 : Int) * 6193140617986554626932321 * 613120921180668908066299779 := rfl
  have hBridge23 : ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH4) = N3.frac (5775933657569637178822132612553401172326620368660) (3797144080701333491434235893606282821712508330257059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3797144080701333491434235893606282821712508330257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3797144080701333491434235893606282821712508330257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3797144080701333491434235893606282821712508330257059 + (5775933657569637178822132612553401172326620368660 : Int) * 7) * (3797144080701333491434235893606282821712508330257059 : Int) = (548225088043474421669427260270593804274113524691097 : Int) * 7 * 3797144080701333491434235893606282821712508330257059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH4)) = N3.frac (548225088043474421669427260270593804274113524691097) (3797144080701333491434235893606282821712508330257059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3797144080701333491434235893606282821712508330257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3797144080701333491434235893606282821712508330257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548225088043474421669427260270593804274113524691097 : Int) * 3797144080701333491434235893606282821712508330257059 = (548225088043474421669427260270593804274113524691097 : Int) * 3797144080701333491434235893606282821712508330257059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH4)) = q11EdgeS003G035082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 3 2 q11EdgeS003G035082E2LogH4 q11EdgeS003G035082E2LogH3 q11EdgeS003G035082E2LogH4_exact hBridge32
theorem q11EdgeS003G035082E2LogH2_exact : hsum (q11EdgeS003G035082E2LogY ^ 2) 2 4 = q11EdgeS003G035082E2LogH2 := by
  have hBridge1 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt2 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge6 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge8 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E2LogH2 = N3.frac (23746106864607462961494148957432087125135701299036705258486635284660995832224) (117581236192693221769041814719295427436085426100267768428829339022892627519695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E2LogH3 = N3.frac (548225088043474421669427260270593804274113524691097) (3797144080701333491434235893606282821712508330257059) := rfl
  have hInt19 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3797144080701333491434235893606282821712508330257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23516247238538644353808362943859085487217085220053553685765867804578525503939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83855931106381861584481 : Int) * (548225088043474421669427260270593804274113524691097 : Int) * (23516247238538644353808362943859085487217085220053553685765867804578525503939 : Int) = (45971925213763721537157202714600327583723215796630314544153496016494065657 : Int) * 6193140617986554626932321 * 3797144080701333491434235893606282821712508330257059 := rfl
  have hBridge23 : ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH3) = N3.frac (45971925213763721537157202714600327583723215796630314544153496016494065657) (23516247238538644353808362943859085487217085220053553685765867804578525503939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23516247238538644353808362943859085487217085220053553685765867804578525503939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117581236192693221769041814719295427436085426100267768428829339022892627519695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23516247238538644353808362943859085487217085220053553685765867804578525503939 + (45971925213763721537157202714600327583723215796630314544153496016494065657 : Int) * 5) * (117581236192693221769041814719295427436085426100267768428829339022892627519695 : Int) = (23746106864607462961494148957432087125135701299036705258486635284660995832224 : Int) * 5 * 23516247238538644353808362943859085487217085220053553685765867804578525503939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH3)) = N3.frac (23746106864607462961494148957432087125135701299036705258486635284660995832224) (117581236192693221769041814719295427436085426100267768428829339022892627519695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117581236192693221769041814719295427436085426100267768428829339022892627519695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117581236192693221769041814719295427436085426100267768428829339022892627519695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23746106864607462961494148957432087125135701299036705258486635284660995832224 : Int) * 117581236192693221769041814719295427436085426100267768428829339022892627519695 = (23746106864607462961494148957432087125135701299036705258486635284660995832224 : Int) * 117581236192693221769041814719295427436085426100267768428829339022892627519695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH3)) = q11EdgeS003G035082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 2 3 q11EdgeS003G035082E2LogH3 q11EdgeS003G035082E2LogH2 q11EdgeS003G035082E2LogH3_exact hBridge32
theorem q11EdgeS003G035082E2LogH1_exact : hsum (q11EdgeS003G035082E2LogY ^ 2) 1 5 = q11EdgeS003G035082E2LogH1 := by
  have hBridge1 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt2 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge6 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge8 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E2LogH1 = N3.frac (244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109) (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E2LogH2 = N3.frac (23746106864607462961494148957432087125135701299036705258486635284660995832224) (117581236192693221769041814719295427436085426100267768428829339022892627519695) := rfl
  have hInt19 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117581236192693221769041814719295427436085426100267768428829339022892627519695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83855931106381861584481 : Int) * (23746106864607462961494148957432087125135701299036705258486635284660995832224 : Int) * (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) = (1991251901283304809825074242543100501051264620043571819341074496521264656294291889103176393878115744 : Int) * 6193140617986554626932321 * 117581236192693221769041814719295427436085426100267768428829339022892627519695 := rfl
  have hBridge23 : ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH2) = N3.frac (1991251901283304809825074242543100501051264620043571819341074496521264656294291889103176393878115744) (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 + (1991251901283304809825074242543100501051264620043571819341074496521264656294291889103176393878115744 : Int) * 3) * (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) = (244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109 : Int) * 3 * 728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH2)) = N3.frac (244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109) (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109 : Int) * 728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 = (244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109 : Int) * 728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH2)) = q11EdgeS003G035082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 1 4 q11EdgeS003G035082E2LogH2 q11EdgeS003G035082E2LogH1 q11EdgeS003G035082E2LogH2_exact hBridge32
theorem q11EdgeS003G035082E2LogH0_exact : hsum (q11EdgeS003G035082E2LogY ^ 2) 0 6 = q11EdgeS003G035082E2LogH0 := by
  have hBridge1 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt2 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge6 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge8 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E2LogH0 = N3.frac (4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924) (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E2LogH1 = N3.frac (244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109) (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095) := rfl
  have hInt19 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83855931106381861584481 : Int) * (244723628493963019131413419893528769963880415620692191781198461360963100199283195795712271640831303109 : Int) * (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) = (20521527731093552021732208017224138434201688103128176998684439945441677898239683162351029348919295375711251331695226721451429 : Int) * 6193140617986554626932321 * 728197129778039142964765036952957008388487453001945859885572160593325506628966711719827285740859562095 := rfl
  have hBridge23 : ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH1) = N3.frac (20521527731093552021732208017224138434201688103128176998684439945441677898239683162351029348919295375711251331695226721451429) (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 + (20521527731093552021732208017224138434201688103128176998684439945441677898239683162351029348919295375711251331695226721451429 : Int) * 1) * (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) = (4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924 : Int) * 1 * 4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH1)) = N3.frac (4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924) (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924 : Int) * 4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 = (4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924 : Int) * 4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082E2LogY ^ 2) * q11EdgeS003G035082E2LogH1)) = q11EdgeS003G035082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 0 5 q11EdgeS003G035082E2LogH1 q11EdgeS003G035082E2LogH0 q11EdgeS003G035082E2LogH1_exact hBridge32
theorem q11EdgeS003G035082E2LogP0_exact : (q11EdgeS003G035082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082E2LogP0 := by
  have hBridge1 : q11EdgeS003G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082E2LogP1_exact : (q11EdgeS003G035082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082E2LogP1 := by
  have hBridge1 : q11EdgeS003G035082E2LogP1 = N3.frac (83855931106381861584481) (6193140617986554626932321) := rfl
  have hBridge2 : q11EdgeS003G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt4 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge8 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge10 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (83855931106381861584481 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 1 * 6193140617986554626932321 := rfl
  have hBridge15 : (q11EdgeS003G035082E2LogP0 * (q11EdgeS003G035082E2LogY ^ 2)) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83855931106381861584481 : Int) * 6193140617986554626932321 = (83855931106381861584481 : Int) * 6193140617986554626932321 := rfl
  have hBridge19 : (q11EdgeS003G035082E2LogP0 * (q11EdgeS003G035082E2LogY ^ 2)) = q11EdgeS003G035082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 0 q11EdgeS003G035082E2LogP0 q11EdgeS003G035082E2LogP1 q11EdgeS003G035082E2LogP0_exact hBridge19
theorem q11EdgeS003G035082E2LogP2_exact : (q11EdgeS003G035082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082E2LogP2 := by
  have hBridge1 : q11EdgeS003G035082E2LogP2 = N3.frac (7031817181718261100676679287801674339900039361) (38354990714154883751860968622285685067803114447041) := rfl
  have hBridge2 : q11EdgeS003G035082E2LogP1 = N3.frac (83855931106381861584481) (6193140617986554626932321) := rfl
  have hBridge3 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt4 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge8 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge10 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge9.trans hBridge8
  have hInt11 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38354990714154883751860968622285685067803114447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83855931106381861584481 : Int) * (83855931106381861584481 : Int) * (38354990714154883751860968622285685067803114447041 : Int) = (7031817181718261100676679287801674339900039361 : Int) * 6193140617986554626932321 * 6193140617986554626932321 := rfl
  have hBridge15 : (q11EdgeS003G035082E2LogP1 * (q11EdgeS003G035082E2LogY ^ 2)) = N3.frac (7031817181718261100676679287801674339900039361) (38354990714154883751860968622285685067803114447041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38354990714154883751860968622285685067803114447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38354990714154883751860968622285685067803114447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7031817181718261100676679287801674339900039361 : Int) * 38354990714154883751860968622285685067803114447041 = (7031817181718261100676679287801674339900039361 : Int) * 38354990714154883751860968622285685067803114447041 := rfl
  have hBridge19 : (q11EdgeS003G035082E2LogP1 * (q11EdgeS003G035082E2LogY ^ 2)) = q11EdgeS003G035082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 1 q11EdgeS003G035082E2LogP1 q11EdgeS003G035082E2LogP2 q11EdgeS003G035082E2LogP1_exact hBridge19
theorem q11EdgeS003G035082E2LogP3_exact : (q11EdgeS003G035082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082E2LogP3 := by
  have hBridge1 : q11EdgeS003G035082E2LogP3 = N3.frac (589659577142838766411255003428790813452231149561423252055545726756641) (237537850894329740947559221655142277648657426465187410967331998026045712161) := rfl
  have hBridge2 : q11EdgeS003G035082E2LogP2 = N3.frac (7031817181718261100676679287801674339900039361) (38354990714154883751860968622285685067803114447041) := rfl
  have hBridge3 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt4 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge8 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge10 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge9.trans hBridge8
  have hInt11 : (38354990714154883751860968622285685067803114447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237537850894329740947559221655142277648657426465187410967331998026045712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031817181718261100676679287801674339900039361 : Int) * (83855931106381861584481 : Int) * (237537850894329740947559221655142277648657426465187410967331998026045712161 : Int) = (589659577142838766411255003428790813452231149561423252055545726756641 : Int) * 38354990714154883751860968622285685067803114447041 * 6193140617986554626932321 := rfl
  have hBridge15 : (q11EdgeS003G035082E2LogP2 * (q11EdgeS003G035082E2LogY ^ 2)) = N3.frac (589659577142838766411255003428790813452231149561423252055545726756641) (237537850894329740947559221655142277648657426465187410967331998026045712161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237537850894329740947559221655142277648657426465187410967331998026045712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237537850894329740947559221655142277648657426465187410967331998026045712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589659577142838766411255003428790813452231149561423252055545726756641 : Int) * 237537850894329740947559221655142277648657426465187410967331998026045712161 = (589659577142838766411255003428790813452231149561423252055545726756641 : Int) * 237537850894329740947559221655142277648657426465187410967331998026045712161 := rfl
  have hBridge19 : (q11EdgeS003G035082E2LogP2 * (q11EdgeS003G035082E2LogY ^ 2)) = q11EdgeS003G035082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 2 q11EdgeS003G035082E2LogP2 q11EdgeS003G035082E2LogP3 q11EdgeS003G035082E2LogP2_exact hBridge19
theorem q11EdgeS003G035082E2LogP4_exact : (q11EdgeS003G035082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082E2LogP4 := by
  have hBridge1 : q11EdgeS003G035082E2LogP4 = N3.frac (49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321) (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681) := rfl
  have hBridge2 : q11EdgeS003G035082E2LogP3 = N3.frac (589659577142838766411255003428790813452231149561423252055545726756641) (237537850894329740947559221655142277648657426465187410967331998026045712161) := rfl
  have hBridge3 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt4 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge8 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge10 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge9.trans hBridge8
  have hInt11 : (237537850894329740947559221655142277648657426465187410967331998026045712161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (589659577142838766411255003428790813452231149561423252055545726756641 : Int) * (83855931106381861584481 : Int) * (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 : Int) = (49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321 : Int) * 237537850894329740947559221655142277648657426465187410967331998026045712161 * 6193140617986554626932321 := rfl
  have hBridge15 : (q11EdgeS003G035082E2LogP3 * (q11EdgeS003G035082E2LogY ^ 2)) = N3.frac (49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321) (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321 : Int) * 1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 = (49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321 : Int) * 1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 := rfl
  have hBridge19 : (q11EdgeS003G035082E2LogP3 * (q11EdgeS003G035082E2LogY ^ 2)) = q11EdgeS003G035082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 3 q11EdgeS003G035082E2LogP3 q11EdgeS003G035082E2LogP4 q11EdgeS003G035082E2LogP3_exact hBridge19
theorem q11EdgeS003G035082E2LogP5_exact : (q11EdgeS003G035082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082E2LogP5 := by
  have hBridge1 : q11EdgeS003G035082E2LogP5 = N3.frac (4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401) (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601) := rfl
  have hBridge2 : q11EdgeS003G035082E2LogP4 = N3.frac (49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321) (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681) := rfl
  have hBridge3 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt4 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge8 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge10 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge9.trans hBridge8
  have hInt11 : (1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49446452877108148257880387292726589507417050447488656216052504519400995055417385609349288321 : Int) * (83855931106381861584481 : Int) * (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 : Int) = (4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401 : Int) * 1471105312682907359524777852430216178562600915155446181587014465845102033593872144888539971193655681 * 6193140617986554626932321 := rfl
  have hBridge15 : (q11EdgeS003G035082E2LogP4 * (q11EdgeS003G035082E2LogY ^ 2)) = N3.frac (4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401) (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401 : Int) * 9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 = (4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401 : Int) * 9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 := rfl
  have hBridge19 : (q11EdgeS003G035082E2LogP4 * (q11EdgeS003G035082E2LogY ^ 2)) = q11EdgeS003G035082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 4 q11EdgeS003G035082E2LogP4 q11EdgeS003G035082E2LogP5 q11EdgeS003G035082E2LogP4_exact hBridge19
theorem q11EdgeS003G035082E2LogP6_exact : (q11EdgeS003G035082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082E2LogP6 := by
  have hBridge1 : q11EdgeS003G035082E2LogP6 = N3.frac (347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881) (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921) := rfl
  have hBridge2 : q11EdgeS003G035082E2LogP5 = N3.frac (4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401) (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601) := rfl
  have hBridge3 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hInt4 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge8 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge10 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge9.trans hBridge8
  have hInt11 : (9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4146378345917738065666669297074428809114481171770356770555370998607578780997793817109099480207487099951626768146401 : Int) * (83855931106381861584481 : Int) * (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 : Int) = (347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881 : Int) * 9110762065312324562853164638682059597823443930107132157196198395549206517031299387309339176282042805675531405424970564165601 * 6193140617986554626932321 := rfl
  have hBridge15 : (q11EdgeS003G035082E2LogP5 * (q11EdgeS003G035082E2LogY ^ 2)) = N3.frac (347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881) (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881 : Int) * 56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 = (347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881 : Int) * 56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 := rfl
  have hBridge19 : (q11EdgeS003G035082E2LogP5 * (q11EdgeS003G035082E2LogY ^ 2)) = q11EdgeS003G035082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2LogY ^ 2) 5 q11EdgeS003G035082E2LogP5 q11EdgeS003G035082E2LogP6 q11EdgeS003G035082E2LogP5_exact hBridge19
def q11EdgeS003G035082E2LogPositive : QI := ⟨((-1267199511033 : Rat) / 1099511627776), ((-316799877757 : Rat) / 274877906944)⟩
theorem q11EdgeS003G035082E2LogPositive_exact : logPos q11EdgeS003G035082E2LogArgument q11EdgeS003G035082E2LogK = q11EdgeS003G035082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082E2LogArgument q11EdgeS003G035082E2LogK q11EdgeS003G035082E2LogDown q11EdgeS003G035082E2LogUp q11EdgeS003G035082E2LogY q11EdgeS003G035082E2LogH0 q11EdgeS003G035082E2LogP6 q11EdgeS003G035082E2LogPositive
    q11EdgeS003G035082E2LogDown_exact q11EdgeS003G035082E2LogUp_exact q11EdgeS003G035082E2LogY_exact q11EdgeS003G035082E2LogH0_exact q11EdgeS003G035082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E2LogDown = N3.frac (1389090513585) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082E2LogUp = N3.frac (694545256793) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082E2LogY = N3.frac (289578885809) (2488602141361) := rfl
  have hBridge7 : q11EdgeS003G035082E2LogH0 = N3.frac (4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924) (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495) := rfl
  have hBridge8 : q11EdgeS003G035082E2LogP6 = N3.frac (347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881) (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1389090513585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1389090513584 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2488602141361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2488602141360 rfl
  have hInt15 : (0 : Int) * 2488602141361 ≤ (289578885809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289578885809 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G035082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289578885809 : Int) * (4530348750060694210634048704164843639356806433506158594810802645742298903828732879880473921608530484185099297017055655983423924 : Int) * (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 : Int) = (1311893343368771650640464583190695678953644628415196451224961319311044254312966511516071471314279066680132349750228134129421504084834694516 : Int) * 2488602141361 * 4509827222329600658612316496147619500922604745403030417812118205796857225930493196718122892259611188809388045685360429261972495 := rfl
  have hBridge21 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0) = N3.frac (1311893343368771650640464583190695678953644628415196451224961319311044254312966511516071471314279066680132349750228134129421504084834694516) (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1311893343368771650640464583190695678953644628415196451224961319311044254312966511516071471314279066680132349750228134129421504084834694516 : Int) * (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 : Int) = (2623786686737543301280929166381391357907289256830392902449922638622088508625933023032142942628558133360264699500456268258843008169669389032 : Int) * 1 * 11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) = N3.frac (2623786686737543301280929166381391357907289256830392902449922638622088508625933023032142942628558133360264699500456268258843008169669389032) (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (140417461114463485333252424030213113987805054087290781723969496926978115029523714387583300212480055494032844028946950687853497990466516007256216651458996768522481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289578885809 : Int) * (347698416916271422182927779911797751934776233889745679079506309781778488324691545543540262139146074693282434724936933393987423905237602881 : Int) * (140417461114463485333252424030213113987805054087290781723969496926978115029523714387583300212480055494032844028946950687853497990466516007256216651458996768522481 : Int) = (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729 : Int) * 2488602141361 * 56424230607496828511306046062600261726290285146909703950919768095102703179419806880176090762567774681001480890836144340623891588744434477973663289921 := rfl
  have hBridge31 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) = N3.frac (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729) (140417461114463485333252424030213113987805054087290781723969496926978115029523714387583300212480055494032844028946950687853497990466516007256216651458996768522481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2488602141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (289578885809 : Int) * (289578885809 : Int) * (6193140617986554626932321 : Int) = (83855931106381861584481 : Int) * 2488602141361 * 2488602141361 := rfl
  have hBridge36 : (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) = N3.frac (83855931106381861584481) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G035082E2LogY ^ 2) = (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogY) := pow_two q11EdgeS003G035082E2LogY
  have hBridge38 : (q11EdgeS003G035082E2LogY ^ 2) = N3.frac (83855931106381861584481) (6193140617986554626932321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6193140617986554626932321 - (83855931106381861584481 : Int) * 1) * (6193140617986554626932321 : Int) = (6109284686880172765347840 : Int) * 1 * 6193140617986554626932321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2)) = N3.frac (6109284686880172765347840) (6193140617986554626932321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (140417461114463485333252424030213113987805054087290781723969496926978115029523714387583300212480055494032844028946950687853497990466516007256216651458996768522481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6193140617986554626932321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138516190390664611090634353882352521734809852358834656479496809195382563970643587216675805345335593072872559825594693727397581457173765868805953981884028671754240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6109284686880172765347840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729 : Int) * 6193140617986554626932321 * (138516190390664611090634353882352521734809852358834656479496809195382563970643587216675805345335593072872559825594693727397581457173765868805953981884028671754240 : Int) = (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729 : Int) * 140417461114463485333252424030213113987805054087290781723969496926978115029523714387583300212480055494032844028946950687853497990466516007256216651458996768522481 * (6109284686880172765347840 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))) = N3.frac (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729) (138516190390664611090634353882352521734809852358834656479496809195382563970643587216675805345335593072872559825594693727397581457173765868805953981884028671754240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (138516190390664611090634353882352521734809852358834656479496809195382563970643587216675805345335593072872559825594693727397581457173765868805953981884028671754240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729 : Int) * (69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 : Int) = (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729 : Int) * 1 * 138516190390664611090634353882352521734809852358834656479496809195382563970643587216675805345335593072872559825594693727397581457173765868805953981884028671754240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2)))) = N3.frac (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729) (69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G035082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G035082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G035082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G035082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((694545256793 : Int) * 1099511627776 - (1389090513585 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G035082E2LogUp - q11EdgeS003G035082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1389090513585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1389090513585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1389090513585 : Int) = (1 : Int) * 1099511627776 * (1389090513585 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G035082E2LogUp - q11EdgeS003G035082E2LogDown) / q11EdgeS003G035082E2LogDown) = N3.frac (1) (1389090513585) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2623786686737543301280929166381391357907289256830392902449922638622088508625933023032142942628558133360264699500456268258843008169669389032 : Int) * 69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 - (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729 : Int) * 11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695) * (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) = (534315327560868630551986988407248477131295710005009252866101577586700388480400111898285461457893390269840532692377901993658354362797216694835030110620694174310639 : Int) * 11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 * 69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) = N3.frac (534315327560868630551986988407248477131295710005009252866101577586700388480400111898285461457893390269840532692377901993658354362797216694835030110620694174310639) (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G035082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((534315327560868630551986988407248477131295710005009252866101577586700388480400111898285461457893390269840532692377901993658354362797216694835030110620694174310639 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960) * (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 : Int) = (-251205844675877151579869203251712512078788797243849604695817685360842228744852273560082279404419648044034436875889382320361366265023180272710223215374523803865039676471078742081 : Int) * 2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) + ((q11EdgeS003G035082E2LogK : Rat) * L2.hi)) = N3.frac (-251205844675877151579869203251712512078788797243849604695817685360842228744852273560082279404419648044034436875889382320361366265023180272710223215374523803865039676471078742081) (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2623786686737543301280929166381391357907289256830392902449922638622088508625933023032142942628558133360264699500456268258843008169669389032 : Int) * 69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 + (100686120168167036078360073088372365299423475849525739898215517912392612579508492782100568407585707232376618864598008560024123034236876641689988415729 : Int) * 11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695) * (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) = (534315327567513914483086012788420241955128286114771202272170276419982612662618024328533021981512027784741189369714758838721822927758808815094663968972233409748753 : Int) * 11223165682657574833958606759041630397158636284539801718745855883521312175814611545099562847193623096404317970552582861110438915903683865695 * 69258095195332305545317176941176260867404926179417328239748404597691281985321793608337902672667796536436279912797346863698790728586882934402976990942014335877120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) = N3.frac (534315327567513914483086012788420241955128286114771202272170276419982612662618024328533021981512027784741189369714758838721822927758808815094663968972233409748753) (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1389090513585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((534315327567513914483086012788420241955128286114771202272170276419982612662618024328533021981512027784741189369714758838721822927758808815094663968972233409748753 : Int) * 1389090513585 + (1 : Int) * 2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960) * (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) = (534315327569159247972224489102993890040386811293935049411705035632094417800717334275895338226679700155688372527604697641980137489868229884338807465132929091821329 : Int) * 2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 * 1389090513585 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) + ((q11EdgeS003G035082E2LogUp - q11EdgeS003G035082E2LogDown) / q11EdgeS003G035082E2LogDown)) = N3.frac (534315327569159247972224489102993890040386811293935049411705035632094417800717334275895338226679700155688372527604697641980137489868229884338807465132929091821329) (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G035082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((534315327569159247972224489102993890040386811293935049411705035632094417800717334275895338226679700155688372527604697641980137489868229884338807465132929091821329 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960) * (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 : Int) = (-251205844675086496689350200816158260877628172266066074483143336227042144346187740223342023916995031395932807484064386304838735802251226872812848342919025185626467891364212578239 : Int) * 2285517141445966082995466839058816608624362563920771831911697351723812305515619189075150788198037285702397237122312446502060094043367136835298240701086473083944960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) + ((q11EdgeS003G035082E2LogUp - q11EdgeS003G035082E2LogDown) / q11EdgeS003G035082E2LogDown)) + ((q11EdgeS003G035082E2LogK : Rat) * L2.lo)) = N3.frac (-251205844675086496689350200816158260877628172266066074483143336227042144346187740223342023916995031395932807484064386304838735802251226872812848342919025185626467891364212578239) (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1267199511033 : Int) * 217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 ≤ (-251205844675877151579869203251712512078788797243849604695817685360842228744852273560082279404419648044034436875889382320361366265023180272710223215374523803865039676471078742081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38744528231868668657801406206804069580679826003455590511541406090177265551501959016160128974956934435260736224801111706864575791531699249101248370788433872459804907849220358144 rfl
  have hInt114 : (-251205844675877151579869203251712512078788797243849604695817685360842228744852273560082279404419648044034436875889382320361366265023180272710223215374523803865039676471078742081 : Int) * 1099511627776 < ((-1267199511033 : Int)+1) * 217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179219371518456160729431072798896672056012465630223974146785444011657251499777031641183810634383474433757554974149889126843242625384874927238686998806757423540195092150779641855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) + ((q11EdgeS003G035082E2LogK : Rat) * L2.hi))) = N3.frac (-1267199511033) 1099511627776 := root129_rdn_cert (-1267199511033 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1267199511028 : Int)-1) * 217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 < (-251205844675086496689350200816158260877628172266066074483143336227042144346187740223342023916995031395932807484064386304838735802251226872812848342919025185626467891364212578239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36223174914172788484834765128923092794163800169986414184100423424662366985081053071140919384606811842573847780998691859747953924245519906567178753618534040736294827943354433535 rfl
  have hInt118 : (-251205844675086496689350200816158260877628172266066074483143336227042144346187740223342023916995031395932807484064386304838735802251226872812848342919025185626467891364212578239 : Int) * 1099511627776 ≤ (-1267199511028 : Int) * 217963899750324829387232479005700741636692291633679564658326850101834517051278990657343939609340408869018291198951000833707818416916574176339935369595191296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181740724836152040902397713876777648842528491463693150474226426677172150066197937586203020224733597026444443417952308973959864492671054269772756615976657255263705172056645566464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) + ((q11EdgeS003G035082E2LogUp - q11EdgeS003G035082E2LogDown) / q11EdgeS003G035082E2LogDown)) + ((q11EdgeS003G035082E2LogK : Rat) * L2.lo))) = N3.frac (-1267199511028) 1099511627776 := root129_rup_cert (-1267199511028 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G035082E2LogPositive.lo = N3.frac (-1267199511033) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G035082E2LogPositive.hi = N3.frac (-316799877757) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1267199511033 : Int) * 1099511627776 = (-1267199511033 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) + ((q11EdgeS003G035082E2LogK : Rat) * L2.hi))) = q11EdgeS003G035082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1267199511028 : Int) * 274877906944 = (-316799877757 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082E2LogY * q11EdgeS003G035082E2LogP6) / ((1 : Rat) - (q11EdgeS003G035082E2LogY ^ 2))))) + ((q11EdgeS003G035082E2LogUp - q11EdgeS003G035082E2LogDown) / q11EdgeS003G035082E2LogDown)) + ((q11EdgeS003G035082E2LogK : Rat) * L2.lo))) = q11EdgeS003G035082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G035082E2LogValue : QI := ⟨((-1267199511033 : Rat) / 1099511627776), ((-316799877757 : Rat) / 274877906944)⟩
theorem q11EdgeS003G035082E2LogValue_exact : logI q11EdgeS003G035082E2LogArgument = q11EdgeS003G035082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082E2LogArgument q11EdgeS003G035082E2LogK q11EdgeS003G035082E2LogPositive q11EdgeS003G035082E2LogValue q11EdgeS003G035082E2LogK_exact q11EdgeS003G035082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E2LogArgument = N3.frac (8688674085815247490198016289601649142697201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (8688674085815247490198016289601649142697201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8688674085815247490198016289601649142697200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082E2LogPositive.lo = N3.frac (-1267199511033) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G035082E2LogPositive.hi = N3.frac (-316799877757) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G035082E2LogValue.lo = N3.frac (-1267199511033) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G035082E2LogValue.hi = N3.frac (-316799877757) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1267199511033 : Int) * 1099511627776 = (-1267199511033 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G035082E2LogPositive.lo = q11EdgeS003G035082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-316799877757 : Int) * 274877906944 = (-316799877757 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G035082E2LogPositive.hi = q11EdgeS003G035082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082E2AtanMagnitude : Rat := ((1505307540847056162649 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082E2AtanReduced : Rat := ((1505307540847056162649 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082E2AtanRatio : Rat := ((476305847744112325298 : Rat) / 6573926008747056162649)
def q11EdgeS003G035082E2AtanDown : Rat := ((79663783449 : Rat) / 1099511627776)
def q11EdgeS003G035082E2AtanUp : Rat := ((39831891725 : Rat) / 549755813888)
def q11EdgeS003G035082E2AtanIndex : Nat := 2
theorem q11EdgeS003G035082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082E2AtanArgument = q11EdgeS003G035082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082E2AtanArgument = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (1505307540847056162649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505307540847056162649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082E2AtanMagnitude = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1505307540847056162649 : Int) * 2534309233950000000000 = (1505307540847056162649 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082E2AtanArgument = q11EdgeS003G035082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082E2AtanMagnitude = q11EdgeS003G035082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G035082E2AtanMagnitude = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1505307540847056162649 : Int) * 1 ≤ (1 : Int) * 2534309233950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029001693102943837351 rfl
  have hBridge6 : q11EdgeS003G035082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082E2AtanReduced = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1505307540847056162649 : Int) * 2534309233950000000000 = (1505307540847056162649 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082E2AtanMagnitude = q11EdgeS003G035082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082E2AtanIndex_exact : atIdx q11EdgeS003G035082E2AtanReduced = q11EdgeS003G035082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G035082E2AtanReduced = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt12 : (1 : Int) * 2534309233950000000000 ≤ (1505307540847056162649 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9508151092826449301192 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt24 : (3 : Int) * 2534309233950000000000 ≤ (1505307540847056162649 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4439532624926449301192 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1505307540847056162649 : Int) * 8 < (5 : Int) * 2534309233950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629085842973550698807 rfl
  have hBridge37 : q11EdgeS003G035082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G035082E2AtanIndex]
theorem q11EdgeS003G035082E2AtanRatio_exact : (q11EdgeS003G035082E2AtanReduced - (q11EdgeS003G035082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082E2AtanReduced * ((q11EdgeS003G035082E2AtanIndex : Rat) / 4)) = q11EdgeS003G035082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G035082E2AtanReduced = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G035082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G035082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1505307540847056162649 : Int) * 2 - (1 : Int) * 2534309233950000000000) * (2534309233950000000000 : Int) = (238152923872056162649 : Int) * 2534309233950000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS003G035082E2AtanReduced - ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (238152923872056162649) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5068618467900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1505307540847056162649 : Int) * (1 : Int) * (5068618467900000000000 : Int) = (1505307540847056162649 : Int) * 2534309233950000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS003G035082E2AtanReduced * ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1505307540847056162649) (5068618467900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5068618467900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5068618467900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5068618467900000000000 + (1505307540847056162649 : Int) * 1) * (5068618467900000000000 : Int) = (6573926008747056162649 : Int) * 1 * 5068618467900000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082E2AtanReduced * ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6573926008747056162649) (5068618467900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5068618467900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6573926008747056162649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6573926008747056162649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (238152923872056162649 : Int) * 5068618467900000000000 * (6573926008747056162649 : Int) = (476305847744112325298 : Int) * 2534309233950000000000 * (6573926008747056162649 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082E2AtanReduced - ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082E2AtanReduced * ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (476305847744112325298) (6573926008747056162649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082E2AtanRatio = N3.frac (476305847744112325298) (6573926008747056162649) := rfl
  have hInt35 : (6573926008747056162649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6573926008747056162649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (476305847744112325298 : Int) * 6573926008747056162649 = (476305847744112325298 : Int) * 6573926008747056162649 := rfl
  have hBridge38 : ((q11EdgeS003G035082E2AtanReduced - ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082E2AtanReduced * ((q11EdgeS003G035082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082E2AtanDown_exact : rdn q11EdgeS003G035082E2AtanRatio = q11EdgeS003G035082E2AtanDown := by
  have hBridge1 : q11EdgeS003G035082E2AtanRatio = N3.frac (476305847744112325298) (6573926008747056162649) := rfl
  have hInt2 : 0 < (6573926008747056162649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79663783449 : Int) * 6573926008747056162649 ≤ (476305847744112325298 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782198351077546080847 rfl
  have hInt4 : (476305847744112325298 : Int) * 1099511627776 < ((79663783449 : Int)+1) * 6573926008747056162649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4791727657669510081801 rfl
  have hBridge5 : (rdn q11EdgeS003G035082E2AtanRatio) = N3.frac (79663783449) 1099511627776 := root129_rdn_cert (79663783449 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79663783449 : Int) * 1099511627776 = (79663783449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082E2AtanRatio) = q11EdgeS003G035082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082E2AtanUp_exact : rup q11EdgeS003G035082E2AtanRatio = q11EdgeS003G035082E2AtanUp := by
  have hBridge1 : q11EdgeS003G035082E2AtanRatio = N3.frac (476305847744112325298) (6573926008747056162649) := rfl
  have hInt2 : 0 < (6573926008747056162649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79663783450 : Int)-1) * 6573926008747056162649 < (476305847744112325298 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1782198351077546080846 rfl
  have hInt4 : (476305847744112325298 : Int) * 1099511627776 ≤ (79663783450 : Int) * 6573926008747056162649 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4791727657669510081802 rfl
  have hBridge5 : (rup q11EdgeS003G035082E2AtanRatio) = N3.frac (79663783450) 1099511627776 := root129_rup_cert (79663783450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082E2AtanUp = N3.frac (39831891725) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79663783450 : Int) * 549755813888 = (39831891725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082E2AtanRatio) = q11EdgeS003G035082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082E2AtanH0 : Rat := ((992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G035082E2AtanH1 : Rat := ((819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G035082E2AtanH2 : Rat := ((135539164399301488292117170026973918356191578090406879189204018395262589677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G035082E2AtanH3 : Rat := ((16011159766636969861986326407194214754824898232615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G035082E2AtanH4 : Rat := ((13241067150220238424747527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082E2AtanP1 : Rat := ((6346318393409166335601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082E2AtanP2 : Rat := ((40275757150523502132009491108575150160031201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082E2AtanP3 : Rat := ((255602778412848055125982022219104069926791389779488288244997086801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082E2AtanP4 : Rat := ((1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082E2AtanP5 : Rat := ((10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082E2AtanP6 : Rat := ((65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082E2AtanH6_exact : hsum (-q11EdgeS003G035082E2AtanDown ^ 2) 6 0 = q11EdgeS003G035082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge8 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (-6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082E2AtanH5_exact : hsum (-q11EdgeS003G035082E2AtanDown ^ 2) 5 1 = q11EdgeS003G035082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge8 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (-6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6346318393409166335601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH6)) = q11EdgeS003G035082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E2AtanDown ^ 2) 5 0 q11EdgeS003G035082E2AtanH6 q11EdgeS003G035082E2AtanH5 q11EdgeS003G035082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e24889b0bffe45d : q11EdgeS003G035082E2AtanH4 = N3.frac (13241067150220238424747527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanH4_exact : hsum (-q11EdgeS003G035082E2AtanDown ^ 2) 4 2 = q11EdgeS003G035082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge8 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (-6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E2AtanH4 = N3.frac (13241067150220238424747527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e24889b0bffe45d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6346318393409166335601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6346318393409166335601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH5) = N3.frac (-6346318393409166335601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6346318393409166335601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13241067150220238424747527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH5)) = N3.frac (13241067150220238424747527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13241067150220238424747527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13241067150220238424747527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH5)) = q11EdgeS003G035082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E2AtanDown ^ 2) 4 1 q11EdgeS003G035082E2AtanH5 q11EdgeS003G035082E2AtanH4 q11EdgeS003G035082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a85bbcda73860993 : q11EdgeS003G035082E2AtanH3 = N3.frac (16011159766636969861986326407194214754824898232615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanH3_exact : hsum (-q11EdgeS003G035082E2AtanDown ^ 2) 3 3 = q11EdgeS003G035082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge8 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (-6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E2AtanH3 = N3.frac (16011159766636969861986326407194214754824898232615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a85bbcda73860993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E2AtanH4 = N3.frac (13241067150220238424747527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e24889b0bffe45d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6346318393409166335601 : Int) * (13241067150220238424747527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9336892000423176893458107526414065912908534303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH4) = N3.frac (-9336892000423176893458107526414065912908534303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9336892000423176893458107526414065912908534303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16011159766636969861986326407194214754824898232615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH4)) = N3.frac (16011159766636969861986326407194214754824898232615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16011159766636969861986326407194214754824898232615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16011159766636969861986326407194214754824898232615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH4)) = q11EdgeS003G035082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E2AtanDown ^ 2) 3 2 q11EdgeS003G035082E2AtanH4 q11EdgeS003G035082E2AtanH3 q11EdgeS003G035082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2cfb4d64739df934 : q11EdgeS003G035082E2AtanH2 = N3.frac (135539164399301488292117170026973918356191578090406879189204018395262589677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanH2_exact : hsum (-q11EdgeS003G035082E2AtanDown ^ 2) 2 4 = q11EdgeS003G035082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge8 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (-6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E2AtanH2 = N3.frac (135539164399301488292117170026973918356191578090406879189204018395262589677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cfb4d64739df934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E2AtanH3 = N3.frac (16011159766636969861986326407194214754824898232615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a85bbcda73860993
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6346318393409166335601 : Int) * (16011159766636969861986326407194214754824898232615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-101611917726821017159347506046161472504936393803156117231931820853826615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH3) = N3.frac (-101611917726821017159347506046161472504936393803156117231931820853826615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-101611917726821017159347506046161472504936393803156117231931820853826615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135539164399301488292117170026973918356191578090406879189204018395262589677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH3)) = N3.frac (135539164399301488292117170026973918356191578090406879189204018395262589677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135539164399301488292117170026973918356191578090406879189204018395262589677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135539164399301488292117170026973918356191578090406879189204018395262589677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH3)) = q11EdgeS003G035082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E2AtanDown ^ 2) 2 3 q11EdgeS003G035082E2AtanH3 q11EdgeS003G035082E2AtanH2 q11EdgeS003G035082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_352027b5f8e826db : q11EdgeS003G035082E2AtanH1 = N3.frac (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanH1_exact : hsum (-q11EdgeS003G035082E2AtanDown ^ 2) 1 5 = q11EdgeS003G035082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge8 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (-6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E2AtanH1 = N3.frac (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_352027b5f8e826db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E2AtanH2 = N3.frac (135539164399301488292117170026973918356191578090406879189204018395262589677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cfb4d64739df934
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6346318393409166335601 : Int) * (135539164399301488292117170026973918356191578090406879189204018395262589677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-860174692054595894728221057381804070509250125967448451749363608820334231098730819297299740190877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH2) = N3.frac (-860174692054595894728221057381804070509250125967448451749363608820334231098730819297299740190877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-860174692054595894728221057381804070509250125967448451749363608820334231098730819297299740190877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH2)) = N3.frac (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH2)) = q11EdgeS003G035082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E2AtanDown ^ 2) 1 4 q11EdgeS003G035082E2AtanH2 q11EdgeS003G035082E2AtanH1 q11EdgeS003G035082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a310bd6cbc840f61 : q11EdgeS003G035082E2AtanH0 = N3.frac (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanH0_exact : hsum (-q11EdgeS003G035082E2AtanDown ^ 2) 0 6 = q11EdgeS003G035082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge8 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (-6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E2AtanH0 = N3.frac (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a310bd6cbc840f61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E2AtanH1 = N3.frac (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_352027b5f8e826db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6346318393409166335601 : Int) * (819774484753386594037898693703132151910513490729408971074362928185093591732250419300948504250009129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1734183297012646510909360551925422019999979043941384538472153925079130151012622877897294716288778823099395969027909233843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH1) = N3.frac (-1734183297012646510909360551925422019999979043941384538472153925079130151012622877897294716288778823099395969027909233843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1734183297012646510909360551925422019999979043941384538472153925079130151012622877897294716288778823099395969027909233843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH1)) = N3.frac (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082E2AtanDown ^ 2)) * q11EdgeS003G035082E2AtanH1)) = q11EdgeS003G035082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E2AtanDown ^ 2) 0 5 q11EdgeS003G035082E2AtanH1 q11EdgeS003G035082E2AtanH0 q11EdgeS003G035082E2AtanH1_exact hBridge33
theorem q11EdgeS003G035082E2AtanP0_exact : (q11EdgeS003G035082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5518283735039ad0 : q11EdgeS003G035082E2AtanP1 = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanP1_exact : (q11EdgeS003G035082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G035082E2AtanP1 = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5518283735039ad0
  have hBridge2 : q11EdgeS003G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge10 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6346318393409166335601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E2AtanP0 * (q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6346318393409166335601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6346318393409166335601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E2AtanP0 * (q11EdgeS003G035082E2AtanDown ^ 2)) = q11EdgeS003G035082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2AtanDown ^ 2) 0 q11EdgeS003G035082E2AtanP0 q11EdgeS003G035082E2AtanP1 q11EdgeS003G035082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eca847cd1649ec4f : q11EdgeS003G035082E2AtanP2 = N3.frac (40275757150523502132009491108575150160031201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanP2_exact : (q11EdgeS003G035082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G035082E2AtanP2 = N3.frac (40275757150523502132009491108575150160031201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eca847cd1649ec4f
  have hBridge2 : q11EdgeS003G035082E2AtanP1 = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5518283735039ad0
  have hBridge3 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge10 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6346318393409166335601 : Int) * (6346318393409166335601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (40275757150523502132009491108575150160031201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E2AtanP1 * (q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (40275757150523502132009491108575150160031201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40275757150523502132009491108575150160031201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (40275757150523502132009491108575150160031201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E2AtanP1 * (q11EdgeS003G035082E2AtanDown ^ 2)) = q11EdgeS003G035082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2AtanDown ^ 2) 1 q11EdgeS003G035082E2AtanP1 q11EdgeS003G035082E2AtanP2 q11EdgeS003G035082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a458e83db076f301 : q11EdgeS003G035082E2AtanP3 = N3.frac (255602778412848055125982022219104069926791389779488288244997086801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanP3_exact : (q11EdgeS003G035082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G035082E2AtanP3 = N3.frac (255602778412848055125982022219104069926791389779488288244997086801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a458e83db076f301
  have hBridge2 : q11EdgeS003G035082E2AtanP2 = N3.frac (40275757150523502132009491108575150160031201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eca847cd1649ec4f
  have hBridge3 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge10 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40275757150523502132009491108575150160031201 : Int) * (6346318393409166335601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (255602778412848055125982022219104069926791389779488288244997086801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E2AtanP2 * (q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (255602778412848055125982022219104069926791389779488288244997086801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255602778412848055125982022219104069926791389779488288244997086801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (255602778412848055125982022219104069926791389779488288244997086801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E2AtanP2 * (q11EdgeS003G035082E2AtanDown ^ 2)) = q11EdgeS003G035082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2AtanDown ^ 2) 2 q11EdgeS003G035082E2AtanP2 q11EdgeS003G035082E2AtanP3 q11EdgeS003G035082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_635e4287dfe15131 : q11EdgeS003G035082E2AtanP4 = N3.frac (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanP4_exact : (q11EdgeS003G035082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G035082E2AtanP4 = N3.frac (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_635e4287dfe15131
  have hBridge2 : q11EdgeS003G035082E2AtanP3 = N3.frac (255602778412848055125982022219104069926791389779488288244997086801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a458e83db076f301
  have hBridge3 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge10 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255602778412848055125982022219104069926791389779488288244997086801 : Int) * (6346318393409166335601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E2AtanP3 * (q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E2AtanP3 * (q11EdgeS003G035082E2AtanDown ^ 2)) = q11EdgeS003G035082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2AtanDown ^ 2) 3 q11EdgeS003G035082E2AtanP3 q11EdgeS003G035082E2AtanP4 q11EdgeS003G035082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f2dca0b231b107c2 : q11EdgeS003G035082E2AtanP5 = N3.frac (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanP5_exact : (q11EdgeS003G035082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G035082E2AtanP5 = N3.frac (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2dca0b231b107c2
  have hBridge2 : q11EdgeS003G035082E2AtanP4 = N3.frac (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_635e4287dfe15131
  have hBridge3 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge10 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1622136614047945011972917065250332543395548935060809235108942008530705332120285293502401 : Int) * (6346318393409166335601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E2AtanP4 * (q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E2AtanP4 * (q11EdgeS003G035082E2AtanDown ^ 2)) = q11EdgeS003G035082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2AtanDown ^ 2) 4 q11EdgeS003G035082E2AtanP4 q11EdgeS003G035082E2AtanP5 q11EdgeS003G035082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c74a90dd4d3c4b7b : q11EdgeS003G035082E2AtanP6 = N3.frac (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanP6_exact : (q11EdgeS003G035082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G035082E2AtanP6 = N3.frac (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c74a90dd4d3c4b7b
  have hBridge2 : q11EdgeS003G035082E2AtanP5 = N3.frac (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2dca0b231b107c2
  have hBridge3 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79663783449 : Int) * (79663783449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6346318393409166335601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E2AtanDown ^ 2) = (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanDown) := pow_two q11EdgeS003G035082E2AtanDown
  have hBridge10 : (q11EdgeS003G035082E2AtanDown ^ 2) = N3.frac (6346318393409166335601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10294595430354939307550540068935071116560800461435811293888849254344003632156661829397259673262661192265278001 : Int) * (6346318393409166335601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E2AtanP5 * (q11EdgeS003G035082E2AtanDown ^ 2)) = N3.frac (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E2AtanP5 * (q11EdgeS003G035082E2AtanDown ^ 2)) = q11EdgeS003G035082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E2AtanDown ^ 2) 5 q11EdgeS003G035082E2AtanP5 q11EdgeS003G035082E2AtanP6 q11EdgeS003G035082E2AtanP5_exact hBridge19
def q11EdgeS003G035082E2AtanSeries : QI := ⟨((1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239 : Rat) / (5005 * 2 ^ 520)), ((1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G035082E2AtanShifted : QI := ⟨((878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Rat) / (477313995361328125 * 2 ^ 520)), ((175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G035082E2AtanPositive : QI := ⟨((878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Rat) / (477313995361328125 * 2 ^ 520)), ((175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G035082E2AtanValue : QI := ⟨((589310758455 : Rat) / 1099511627776), ((589310758457 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_134ed5af4a2d5795 : q11EdgeS003G035082E2AtanSeries.lo = N3.frac (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29a89a95a7f26855 : q11EdgeS003G035082E2AtanSeries.hi = N3.frac (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanSeries_exact : atser q11EdgeS003G035082E2AtanRatio = q11EdgeS003G035082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082E2AtanRatio q11EdgeS003G035082E2AtanDown q11EdgeS003G035082E2AtanUp q11EdgeS003G035082E2AtanH0 q11EdgeS003G035082E2AtanP6 q11EdgeS003G035082E2AtanSeries
    q11EdgeS003G035082E2AtanDown_exact q11EdgeS003G035082E2AtanUp_exact q11EdgeS003G035082E2AtanH0_exact q11EdgeS003G035082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E2AtanDown = N3.frac (79663783449) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082E2AtanUp = N3.frac (39831891725) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082E2AtanH0 = N3.frac (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a310bd6cbc840f61
  have hBridge7 : q11EdgeS003G035082E2AtanP6 = N3.frac (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c74a90dd4d3c4b7b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (79663783449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79663783449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (79663783449 : Int) * (992432019766447160506619520669234149596936751195309667901331698343070204325471237054516166296564286279723325240479875715917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (79060889510527934150700282625630048850166039980972741288187794715521736867188523743589120479319169614895120821591784667875245730457733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanH0) = N3.frac (79060889510527934150700282625630048850166039980972741288187794715521736867188523743589120479319169614895120821591784667875245730457733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (79663783449 : Int) * (65332780332367503734639806335827340580907539854370494673808973342642716334409246422641832817719022803620376749021345916976728413601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5204656464518811063001044291952647430290988118849908083909325944361303031441513274356616900079229722755506546537831123808554425113595370289849 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanP6) = N3.frac (5204656464518811063001044291952647430290988118849908083909325944361303031441513274356616900079229722755506546537831123808554425113595370289849) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5204656464518811063001044291952647430290988118849908083909325944361303031441513274356616900079229722755506546537831123808554425113595370289849 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5204656464518811063001044291952647430290988118849908083909325944361303031441513274356616900079229722755506546537831123808554425113595370289849 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanP6) / (13 : Rat)) = N3.frac (5204656464518811063001044291952647430290988118849908083909325944361303031441513274356616900079229722755506546537831123808554425113595370289849) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((79060889510527934150700282625630048850166039980972741288187794715521736867188523743589120479319169614895120821591784667875245730457733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5204656464518811063001044291952647430290988118849908083909325944361303031441513274356616900079229722755506546537831123808554425113595370289849 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanH0) - ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanP6) / (13 : Rat))) = N3.frac (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((79060889510527934150700282625630048850166039980972741288187794715521736867188523743589120479319169614895120821591784667875245730457733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5204656464518811063001044291952647430290988118849908083909325944361303031441513274356616900079229722755506546537831123808554425113595370289849 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1242523758462698079222508516865088307526925370170379133662118205867083713971107447925017815518397217419299320104795217671949213333576499471998443594722968358969 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanH0) + ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanP6) / (13 : Rat))) = N3.frac (1242523758462698079222508516865088307526925370170379133662118205867083713971107447925017815518397217419299320104795217671949213333576499471998443594722968358969) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39831891725 : Int) * 1099511627776 - (79663783449 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G035082E2AtanUp - q11EdgeS003G035082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1242523758462698079222508516865088307526925370170379133662118205867083713971107447925017815518397217419299320104795217671949213333576499471998443594722968358969 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanH0) + ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G035082E2AtanUp - q11EdgeS003G035082E2AtanDown)) = N3.frac (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082E2AtanSeries.lo = N3.frac (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134ed5af4a2d5795
  have hBridge52 : q11EdgeS003G035082E2AtanSeries.hi = N3.frac (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29a89a95a7f26855
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanH0) - ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanP6) / (13 : Rat))) = q11EdgeS003G035082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanH0) + ((q11EdgeS003G035082E2AtanDown * q11EdgeS003G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G035082E2AtanUp - q11EdgeS003G035082E2AtanDown)) = q11EdgeS003G035082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_02a617112b57e847 : q11EdgeS003G035082E2AtanShifted.lo = N3.frac (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a388908ce8bc4961 : q11EdgeS003G035082E2AtanShifted.hi = N3.frac (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanShifted_exact : atanS q11EdgeS003G035082E2AtanReduced = q11EdgeS003G035082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082E2AtanReduced q11EdgeS003G035082E2AtanRatio q11EdgeS003G035082E2AtanIndex q11EdgeS003G035082E2AtanSeries q11EdgeS003G035082E2AtanShifted
    q11EdgeS003G035082E2AtanIndex_exact q11EdgeS003G035082E2AtanRatio_exact q11EdgeS003G035082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082E2AtanSeries.lo = N3.frac (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134ed5af4a2d5795
  have hBridge9 : q11EdgeS003G035082E2AtanSeries.hi = N3.frac (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29a89a95a7f26855
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1242523758462694071637030837380569796722820566631857809601266691437859103790130289721683605553175962824286259097908695931908379203611166885091106126287845175239 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G035082E2AtanSeries.lo) = N3.frac (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1242523758478322430716840057983153201662040167530650867366156386477133794554032433477810742447099349465132097420450151462211853481168216590273281462680950689849 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G035082E2AtanSeries.hi) = N3.frac (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082E2AtanShifted.lo = N3.frac (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a617112b57e847
  have hBridge21 : q11EdgeS003G035082E2AtanShifted.hi = N3.frac (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a388908ce8bc4961
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G035082E2AtanSeries.lo) = q11EdgeS003G035082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G035082E2AtanSeries.hi) = q11EdgeS003G035082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d93fa0bc867b9403 : q11EdgeS003G035082E2AtanPositive.lo = N3.frac (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74d5d8e96835aab4 : q11EdgeS003G035082E2AtanPositive.hi = N3.frac (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E2AtanPositive_exact : atanP q11EdgeS003G035082E2AtanMagnitude = q11EdgeS003G035082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082E2AtanMagnitude q11EdgeS003G035082E2AtanReduced q11EdgeS003G035082E2AtanShifted q11EdgeS003G035082E2AtanPositive
    q11EdgeS003G035082E2AtanReduced_exact q11EdgeS003G035082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E2AtanMagnitude = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hInt5 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1505307540847056162649 : Int) * 1 ≤ (1 : Int) * 2534309233950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029001693102943837351 rfl
  have hBridge8 : q11EdgeS003G035082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082E2AtanShifted.lo = N3.frac (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a617112b57e847
  have hBridge10 : q11EdgeS003G035082E2AtanShifted.hi = N3.frac (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a388908ce8bc4961
  have hBridge11 : q11EdgeS003G035082E2AtanPositive.lo = N3.frac (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d93fa0bc867b9403
  have hBridge12 : q11EdgeS003G035082E2AtanPositive.hi = N3.frac (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74d5d8e96835aab4
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G035082E2AtanShifted.lo = q11EdgeS003G035082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G035082E2AtanShifted.hi = q11EdgeS003G035082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G035082E2AtanValue_exact : atanI q11EdgeS003G035082E2AtanArgument = q11EdgeS003G035082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082E2AtanArgument q11EdgeS003G035082E2AtanMagnitude q11EdgeS003G035082E2AtanPositive q11EdgeS003G035082E2AtanValue
    q11EdgeS003G035082E2AtanMagnitude_exact q11EdgeS003G035082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E2AtanArgument = N3.frac (1505307540847056162649) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (1505307540847056162649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505307540847056162649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082E2AtanPositive.lo = N3.frac (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d93fa0bc867b9403
  have hBridge10 : q11EdgeS003G035082E2AtanPositive.hi = N3.frac (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74d5d8e96835aab4
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (589310758455 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 929014548641682300747998050642307413650612592929621234470936996909364335722705983493913303015466152022093708392386456461511022635558660102160058556931385547154686316518572032 rfl
  have hInt13 : (878105013799752512232009376263636669971019017690564237187411749571361523568670436375755586363213059009536528968381205807970794531958739102957998965868622254060081491431587607 : Int) * 1099511627776 < ((589310758455 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 709317450610336705193603392619905962033816751114932692665450332822750629377833631225163378193648878631925077013457359078602214265656979121030869501551302452845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS003G035082E2AtanPositive.lo) = N3.frac (589310758455) 1099511627776 := root129_rdn_cert (589310758455 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((589310758457 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185886955247606341679788416162429375929786663812838344010577380263147466203684601128792254422650317714759149920744111589085129461557215832192549780539448605114619584822902783 rfl
  have hInt17 : (175621002760248589739969311027474424443555339481115438461711522752061521948362989492305409545408267718336492496848862803785743651738088582776125723795108049440078861339420309 : Int) * 1099511627776 ≤ (589310758457 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141779444602797459508531872490013299207099204996072441416700085683275526816423321815023081819172688416044607160424651518937517918685912012445635831157088994885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS003G035082E2AtanPositive.hi) = N3.frac (589310758457) 1099511627776 := root129_rup_cert (589310758457 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082E2AtanValue.lo = N3.frac (589310758455) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082E2AtanValue.hi = N3.frac (589310758457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (589310758455 : Int) * 1099511627776 = (589310758455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082E2AtanPositive.lo) = q11EdgeS003G035082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (589310758457 : Int) * 1099511627776 = (589310758457 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082E2AtanPositive.hi) = q11EdgeS003G035082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082E2 : EV := ⟨⟨((-212655953199 : Rat) / 1099511627776), ((-212655953197 : Rat) / 1099511627776)⟩, ⟨((-1267199511033 : Rat) / 2199023255552), ((-316799877757 : Rat) / 549755813888)⟩, ⟨((589310758455 : Rat) / 1099511627776), ((589310758457 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082E2AtU_exact : edge q11EdgeS003G035082E2U q11EdgeS003G035082Y = q11EdgeS003G035082E2 := by
  refine q11Edge082_exact q11EdgeS003G035082E2U q11EdgeS003G035082Y q11EdgeS003G035082E2LogArgument q11EdgeS003G035082E2AtanArgument q11EdgeS003G035082E2LogValue q11EdgeS003G035082E2AtanValue q11EdgeS003G035082E2
    q11EdgeS003G035082E2LogArgument_exact q11EdgeS003G035082E2AtanArgument_exact q11EdgeS003G035082E2LogValue_exact q11EdgeS003G035082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E2U = N3.frac (1505307540847056162649) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (1505307540847056162649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505307540847056162649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082E2LogValue.lo = N3.frac (-1267199511033) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G035082E2LogValue.hi = N3.frac (-316799877757) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1267199511033 : Int) * (2199023255552 : Int) = (-1267199511033 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.lo) = N3.frac (-1267199511033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-316799877757 : Int) * (549755813888 : Int) = (-316799877757 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.hi) = N3.frac (-316799877757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082E2AtanValue.lo = N3.frac (589310758455) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082E2AtanValue.hi = N3.frac (589310758457) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1267199511033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3466222766585 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3466222766585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1505307540847056162649 : Int) * (-3466222766585 : Int) * (2306753603073272006092104138752000 : Int) = (-1043546253759229181290018104456733 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1043546253759229181290018104456733) (2306753603073272006092104138752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (589310758455 : Int) * (9010756262004968773797281792 : Int) = (2333587026279038336792578125 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.lo) = N3.frac (2333587026279038336792578125) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1043546253759229181290018104456733 : Int) * 9010756262004968773797281792 + (2333587026279038336792578125 : Int) * 2306753603073272006092104138752000) * (2306753603073272006092104138752000 : Int) = (-446147975031795367071118104456733 : Int) * 2306753603073272006092104138752000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.lo)) = N3.frac (-446147975031795367071118104456733) (2306753603073272006092104138752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-316799877757 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-866555691645 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.hi) - (1 : Rat)) = N3.frac (-866555691645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (576688400768318001523026034688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1505307540847056162649 : Int) * (-866555691645 : Int) * (576688400768318001523026034688000 : Int) = (-260886563439430968437292762073521 : Int) * 5244950450726883005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.hi) - (1 : Rat))) = N3.frac (-260886563439430968437292762073521) (576688400768318001523026034688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (589310758457 : Int) * (9010756262004968773797281792 : Int) = (2333587026286958053148671875 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.hi) = N3.frac (2333587026286958053148671875) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (576688400768318001523026034688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (576688400768318001523026034688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-260886563439430968437292762073521 : Int) * 9010756262004968773797281792 + (2333587026286958053148671875 : Int) * 576688400768318001523026034688000) * (576688400768318001523026034688000 : Int) = (-111536993757065653035777762073521 : Int) * 576688400768318001523026034688000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.hi)) = N3.frac (-111536993757065653035777762073521) (576688400768318001523026034688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2306753603073272006092104138752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-212655953199 : Int) * 2306753603073272006092104138752000 ≤ (-446147975031795367071118104456733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598824891218844026313413274632192 rfl
  have hInt80 : (-446147975031795367071118104456733 : Int) * 1099511627776 < ((-212655953199 : Int)+1) * 2306753603073272006092104138752000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1707928711854427979778690864119807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.lo))) = N3.frac (-212655953199) 1099511627776 := root129_rdn_cert (-212655953199 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (576688400768318001523026034688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-212655953197 : Int)-1) * 576688400768318001523026034688000 < (-111536993757065653035777762073521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544094102393074008307340834504703 rfl
  have hInt84 : (-111536993757065653035777762073521 : Int) * 1099511627776 ≤ (-212655953197 : Int) * 576688400768318001523026034688000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32594298375243993215685200183296 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.hi))) = N3.frac (-212655953197) 1099511627776 := root129_rup_cert (-212655953197 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082E2.g.lo = N3.frac (-212655953199) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-212655953199 : Int) * 1099511627776 = (-212655953199 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.lo))) = q11EdgeS003G035082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082E2.g.hi = N3.frac (-212655953197) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-212655953197 : Int) * 1099511627776 = (-212655953197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E2AtanValue.hi))) = q11EdgeS003G035082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082E2.l.lo = N3.frac (-1267199511033) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1267199511033 : Int) * 2199023255552 = (-1267199511033 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.lo) = q11EdgeS003G035082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082E2.l.hi = N3.frac (-316799877757) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-316799877757 : Int) * 549755813888 = (-316799877757 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E2LogValue.hi) = q11EdgeS003G035082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082E2.a.lo = N3.frac (589310758455) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (589310758455 : Int) * 1099511627776 = (589310758455 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082E2AtanValue.lo = q11EdgeS003G035082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082E2.a.hi = N3.frac (589310758457) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (589310758457 : Int) * 1099511627776 = (589310758457 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082E2AtanValue.hi = q11EdgeS003G035082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082E2_exact : edge (q11EdgeS003G035082X - 2) q11EdgeS003G035082Y = q11EdgeS003G035082E2 := by
  rw [q11EdgeS003G035082E2U_exact]
  exact q11EdgeS003G035082E2AtU_exact

end Li2Lean.P0.Q11Data
end
