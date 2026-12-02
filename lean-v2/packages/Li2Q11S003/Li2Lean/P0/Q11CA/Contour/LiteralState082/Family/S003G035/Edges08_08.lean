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
def q11EdgeS003G035082P08U : Rat := ((5439020378892218416399 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082P08LogArgument : Rat := ((36005665975289087014240654460205539352127201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082P08AtanArgument : Rat := ((5439020378892218416399 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082P08U_exact : q11EdgeS003G035082X - pinnedEdge 8 = q11EdgeS003G035082P08U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (40 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (5439020378892218416399 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 8) = N3.frac (5439020378892218416399) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P08U = N3.frac (5439020378892218416399) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5439020378892218416399 : Int) * 5244950450726883005000 = (5439020378892218416399 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 8) = q11EdgeS003G035082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P08LogArgument_exact : q11EdgeS003G035082P08U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P08LogArgument := by
  have hBridge1 : q11EdgeS003G035082P08U = N3.frac (5439020378892218416399) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5439020378892218416399 : Int) * (5439020378892218416399 : Int) * (27509505230580133188872563402957830025000000 : Int) = (29582942682004851181638154460205539352127201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082P08U * q11EdgeS003G035082P08U) = N3.frac (29582942682004851181638154460205539352127201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08U ^ 2) = (q11EdgeS003G035082P08U * q11EdgeS003G035082P08U) := pow_two q11EdgeS003G035082P08U
  have hBridge8 : (q11EdgeS003G035082P08U ^ 2) = N3.frac (29582942682004851181638154460205539352127201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((29582942682004851181638154460205539352127201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (36005665975289087014240654460205539352127201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P08U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P08LogArgument = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36005665975289087014240654460205539352127201 : Int) * 27509505230580133188872563402957830025000000 = (36005665975289087014240654460205539352127201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082P08U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P08AtanArgument_exact : q11EdgeS003G035082P08U / q11EdgeS003G035082Y = q11EdgeS003G035082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P08U = N3.frac (5439020378892218416399) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5439020378892218416399 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (5439020378892218416399 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P08U / q11EdgeS003G035082Y) = N3.frac (5439020378892218416399) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P08AtanArgument = N3.frac (5439020378892218416399) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5439020378892218416399 : Int) * 2534309233950000000000 = (5439020378892218416399 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P08U / q11EdgeS003G035082Y) = q11EdgeS003G035082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P08LogK : Int := 0
def q11EdgeS003G035082P08LogDown : Rat := ((719544900459 : Rat) / 549755813888)
def q11EdgeS003G035082P08LogUp : Rat := ((1439089800919 : Rat) / 1099511627776)
def q11EdgeS003G035082P08LogY : Rat := ((169789086571 : Rat) / 1269300714347)
theorem q11EdgeS003G035082P08LogK_exact : logRed q11EdgeS003G035082P08LogArgument = q11EdgeS003G035082P08LogK := by
  have hBridge1 : q11EdgeS003G035082P08LogArgument = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5467100747057296598199932702443898620287199 : Int) * 36005665975289087014240654460205539352127201 + (7155585013320403544778108635873743235092568 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P08LogArgument.num = (36005665975289087014240654460205539352127201 : Int) ∧ q11EdgeS003G035082P08LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (-5467100747057296598199932702443898620287199) (7155585013320403544778108635873743235092568) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 36005665975289087014240654460205539352127201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (36005665975289087014240654460205539352127201 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 36005665975289087014240654460205539352127201 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36005665975289087014240654460205539352127201 : Int) * 1 * (27509505230580133188872563402957830025000000 : Int) = (36005665975289087014240654460205539352127201 : Int) * 27509505230580133188872563402957830025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P08LogArgument / pow2z (0 : Int)) = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (36005665975289087014240654460205539352127201 : Int) * 3 ≤ (4 : Int) * 27509505230580133188872563402957830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2021022996453271712768290231214702043618397 rfl
  have hBridge42 : (q11EdgeS003G035082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt45 : (2 : Int) * 27509505230580133188872563402957830025000000 ≤ (36005665975289087014240654460205539352127201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52997987464706994664976836574700958006381603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 36005665975289087014240654460205539352127201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G035082P08LogDown_exact : rdn (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK) = q11EdgeS003G035082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogArgument = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36005665975289087014240654460205539352127201 : Int) * 1 * (27509505230580133188872563402957830025000000 : Int) = (36005665975289087014240654460205539352127201 : Int) * 27509505230580133188872563402957830025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK) = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27509505230580133188872563402957830025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1439089800918 : Int) * 27509505230580133188872563402957830025000000 ≤ (36005665975289087014240654460205539352127201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20799098776103917701230965562870256766734976 rfl
  have hInt18 : (36005665975289087014240654460205539352127201 : Int) * 1099511627776 < ((1439089800918 : Int)+1) * 27509505230580133188872563402957830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6710406454476215487641597840087573258265023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK)) = N3.frac (1439089800918) 1099511627776 := root129_rdn_cert (1439089800918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P08LogDown = N3.frac (719544900459) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439089800918 : Int) * 549755813888 = (719544900459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK)) = q11EdgeS003G035082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P08LogUp_exact : rup (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK) = q11EdgeS003G035082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogArgument = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36005665975289087014240654460205539352127201 : Int) * 1 * (27509505230580133188872563402957830025000000 : Int) = (36005665975289087014240654460205539352127201 : Int) * 27509505230580133188872563402957830025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK) = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27509505230580133188872563402957830025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1439089800919 : Int)-1) * 27509505230580133188872563402957830025000000 < (36005665975289087014240654460205539352127201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20799098776103917701230965562870256766734975 rfl
  have hInt18 : (36005665975289087014240654460205539352127201 : Int) * 1099511627776 ≤ (1439089800919 : Int) * 27509505230580133188872563402957830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6710406454476215487641597840087573258265024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK)) = N3.frac (1439089800919) 1099511627776 := root129_rup_cert (1439089800919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P08LogUp = N3.frac (1439089800919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439089800919 : Int) * 1099511627776 = (1439089800919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P08LogArgument / pow2z q11EdgeS003G035082P08LogK)) = q11EdgeS003G035082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P08LogY_exact : logCoordinate q11EdgeS003G035082P08LogDown = q11EdgeS003G035082P08LogY := by
  have hBridge1 : q11EdgeS003G035082P08LogDown = N3.frac (719544900459) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((719544900459 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (169789086571 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P08LogDown - (1 : Rat)) = N3.frac (169789086571) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((719544900459 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1269300714347 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P08LogDown + (1 : Rat)) = N3.frac (1269300714347) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169789086571 : Int) * 549755813888 * (1269300714347 : Int) = (169789086571 : Int) * 549755813888 * (1269300714347 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P08LogDown - (1 : Rat)) / (q11EdgeS003G035082P08LogDown + (1 : Rat))) = N3.frac (169789086571) (1269300714347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P08LogDown = ((q11EdgeS003G035082P08LogDown - (1 : Rat)) / (q11EdgeS003G035082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P08LogDown = N3.frac (169789086571) (1269300714347) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt23 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169789086571 : Int) * 1269300714347 = (169789086571 : Int) * 1269300714347 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P08LogDown = q11EdgeS003G035082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P08LogH0 : Rat := ((37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372 : Rat) / 37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785)
def q11EdgeS003G035082P08LogH1 : Rat := ((7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307 : Rat) / 23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865)
def q11EdgeS003G035082P08LogH2 : Rat := ((2935710868075371761017047458572261318929283309115132170264016766327252645472 : Rat) / 14490734045900585250220717183414190846749967184650240973911216479563385943985)
def q11EdgeS003G035082P08LogH3 : Rat := ((260605132445753289859350679764636878961031101903935 : Rat) / 1798835014150601923531138096172690134491243509789733)
def q11EdgeS003G035082P08LogH4 : Rat := ((17981822343127380200842868 : Rat) / 159501306040738644672004491)
def q11EdgeS003G035082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P08LogP1 : Rat := ((28828333918614532538041 : Rat) / 1611124303441804491636409)
def q11EdgeS003G035082P08LogP2 : Rat := ((831072836523141129144621621389587113112117681 : Rat) / 2595721521140839716495148767925959790030654415281)
def q11EdgeS003G035082P08LogP3 : Rat := ((23958445241979259904746212815304467345282912221849659986697201202921 : Rat) / 4182030027676936580150279129412464890836931366421425966496743572745565929)
def q11EdgeS003G035082P08LogP4 : Rat := ((690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761 : Rat) / 6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961)
def q11EdgeS003G035082P08LogP5 : Rat := ((19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201 : Rat) / 10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049)
def q11EdgeS003G035082P08LogP6 : Rat := ((574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241 : Rat) / 17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041)
theorem q11EdgeS003G035082P08LogH6_exact : hsum (q11EdgeS003G035082P08LogY ^ 2) 6 0 = q11EdgeS003G035082P08LogH6 := by
  have hBridge1 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt2 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge6 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge8 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P08LogH5_exact : hsum (q11EdgeS003G035082P08LogY ^ 2) 5 1 = q11EdgeS003G035082P08LogH5 := by
  have hBridge1 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt2 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge6 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge8 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28828333918614532538041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1611124303441804491636409 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH6)) = q11EdgeS003G035082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 5 0 q11EdgeS003G035082P08LogH6 q11EdgeS003G035082P08LogH5 q11EdgeS003G035082P08LogH6_exact hBridge32
theorem q11EdgeS003G035082P08LogH4_exact : hsum (q11EdgeS003G035082P08LogY ^ 2) 4 2 = q11EdgeS003G035082P08LogH4 := by
  have hBridge1 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt2 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge6 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge8 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogH4 = N3.frac (17981822343127380200842868) (159501306040738644672004491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17722367337859849408000499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28828333918614532538041 : Int) * (1 : Int) * (17722367337859849408000499 : Int) = (28828333918614532538041 : Int) * 1611124303441804491636409 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH5) = N3.frac (28828333918614532538041) (17722367337859849408000499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17722367337859849408000499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159501306040738644672004491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17722367337859849408000499 + (28828333918614532538041 : Int) * 9) * (159501306040738644672004491 : Int) = (17981822343127380200842868 : Int) * 9 * 17722367337859849408000499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH5)) = N3.frac (17981822343127380200842868) (159501306040738644672004491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159501306040738644672004491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159501306040738644672004491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17981822343127380200842868 : Int) * 159501306040738644672004491 = (17981822343127380200842868 : Int) * 159501306040738644672004491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH5)) = q11EdgeS003G035082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 4 1 q11EdgeS003G035082P08LogH5 q11EdgeS003G035082P08LogH4 q11EdgeS003G035082P08LogH5_exact hBridge32
theorem q11EdgeS003G035082P08LogH3_exact : hsum (q11EdgeS003G035082P08LogY ^ 2) 3 3 = q11EdgeS003G035082P08LogH3 := by
  have hBridge1 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt2 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge6 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge8 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogH3 = N3.frac (260605132445753289859350679764636878961031101903935) (1798835014150601923531138096172690134491243509789733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P08LogH4 = N3.frac (17981822343127380200842868) (159501306040738644672004491) := rfl
  have hInt19 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159501306040738644672004491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256976430592943131933019728024670019213034787112819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28828333918614532538041 : Int) * (17981822343127380200842868 : Int) * (256976430592943131933019728024670019213034787112819 : Int) = (518385978972879703761564534280979963999473541588 : Int) * 1611124303441804491636409 * 159501306040738644672004491 := rfl
  have hBridge23 : ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH4) = N3.frac (518385978972879703761564534280979963999473541588) (256976430592943131933019728024670019213034787112819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256976430592943131933019728024670019213034787112819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1798835014150601923531138096172690134491243509789733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256976430592943131933019728024670019213034787112819 + (518385978972879703761564534280979963999473541588 : Int) * 7) * (1798835014150601923531138096172690134491243509789733 : Int) = (260605132445753289859350679764636878961031101903935 : Int) * 7 * 256976430592943131933019728024670019213034787112819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH4)) = N3.frac (260605132445753289859350679764636878961031101903935) (1798835014150601923531138096172690134491243509789733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1798835014150601923531138096172690134491243509789733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1798835014150601923531138096172690134491243509789733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260605132445753289859350679764636878961031101903935 : Int) * 1798835014150601923531138096172690134491243509789733 = (260605132445753289859350679764636878961031101903935 : Int) * 1798835014150601923531138096172690134491243509789733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH4)) = q11EdgeS003G035082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 3 2 q11EdgeS003G035082P08LogH4 q11EdgeS003G035082P08LogH3 q11EdgeS003G035082P08LogH4_exact hBridge32
theorem q11EdgeS003G035082P08LogH2_exact : hsum (q11EdgeS003G035082P08LogY ^ 2) 2 4 = q11EdgeS003G035082P08LogH2 := by
  have hBridge1 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt2 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge6 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge8 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogH2 = N3.frac (2935710868075371761017047458572261318929283309115132170264016766327252645472) (14490734045900585250220717183414190846749967184650240973911216479563385943985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P08LogH3 = N3.frac (260605132445753289859350679764636878961031101903935) (1798835014150601923531138096172690134491243509789733) := rfl
  have hInt19 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1798835014150601923531138096172690134491243509789733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2898146809180117050044143436682838169349993436930048194782243295912677188797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28828333918614532538041 : Int) * (260605132445753289859350679764636878961031101903935 : Int) * (2898146809180117050044143436682838169349993436930048194782243295912677188797 : Int) = (7512811779050942194580804377884629915857974437016795096354694082915091335 : Int) * 1611124303441804491636409 * 1798835014150601923531138096172690134491243509789733 := rfl
  have hBridge23 : ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH3) = N3.frac (7512811779050942194580804377884629915857974437016795096354694082915091335) (2898146809180117050044143436682838169349993436930048194782243295912677188797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2898146809180117050044143436682838169349993436930048194782243295912677188797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14490734045900585250220717183414190846749967184650240973911216479563385943985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2898146809180117050044143436682838169349993436930048194782243295912677188797 + (7512811779050942194580804377884629915857974437016795096354694082915091335 : Int) * 5) * (14490734045900585250220717183414190846749967184650240973911216479563385943985 : Int) = (2935710868075371761017047458572261318929283309115132170264016766327252645472 : Int) * 5 * 2898146809180117050044143436682838169349993436930048194782243295912677188797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH3)) = N3.frac (2935710868075371761017047458572261318929283309115132170264016766327252645472) (14490734045900585250220717183414190846749967184650240973911216479563385943985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14490734045900585250220717183414190846749967184650240973911216479563385943985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14490734045900585250220717183414190846749967184650240973911216479563385943985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2935710868075371761017047458572261318929283309115132170264016766327252645472 : Int) * 14490734045900585250220717183414190846749967184650240973911216479563385943985 = (2935710868075371761017047458572261318929283309115132170264016766327252645472 : Int) * 14490734045900585250220717183414190846749967184650240973911216479563385943985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH3)) = q11EdgeS003G035082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 2 3 q11EdgeS003G035082P08LogH3 q11EdgeS003G035082P08LogH2 q11EdgeS003G035082P08LogH3_exact hBridge32
theorem q11EdgeS003G035082P08LogH1_exact : hsum (q11EdgeS003G035082P08LogY ^ 2) 1 5 = q11EdgeS003G035082P08LogH1 := by
  have hBridge1 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt2 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge6 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge8 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogH1 = N3.frac (7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307) (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P08LogH2 = N3.frac (2935710868075371761017047458572261318929283309115132170264016766327252645472) (14490734045900585250220717183414190846749967184650240973911216479563385943985) := rfl
  have hInt19 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14490734045900585250220717183414190846749967184650240973911216479563385943985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28828333918614532538041 : Int) * (2935710868075371761017047458572261318929283309115132170264016766327252645472 : Int) * (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) = (84631653193382552969300044955356846712633034014117345939622766882104132499682150913504539726400352 : Int) * 1611124303441804491636409 * 14490734045900585250220717183414190846749967184650240973911216479563385943985 := rfl
  have hBridge23 : ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH2) = N3.frac (84631653193382552969300044955356846712633034014117345939622766882104132499682150913504539726400352) (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 + (84631653193382552969300044955356846712633034014117345939622766882104132499682150913504539726400352 : Int) * 3) * (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) = (7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307 : Int) * 3 * 23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH2)) = N3.frac (7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307) (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307 : Int) * 23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 = (7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307 : Int) * 23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH2)) = q11EdgeS003G035082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 1 4 q11EdgeS003G035082P08LogH2 q11EdgeS003G035082P08LogH1 q11EdgeS003G035082P08LogH2_exact hBridge32
theorem q11EdgeS003G035082P08LogH0_exact : hsum (q11EdgeS003G035082P08LogY ^ 2) 0 6 = q11EdgeS003G035082P08LogH0 := by
  have hBridge1 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt2 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge6 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge8 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P08LogH0 = N3.frac (37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372) (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P08LogH1 = N3.frac (7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307) (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865) := rfl
  have hInt19 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28828333918614532538041 : Int) * (7866756251880723155349781989882599693265965476296504621521340242562416934910684539318938647013250307 : Int) * (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) = (226785476085565980315356268373097661028754214108461491066040180085600866686649078057816266485049479445039428141317532428587 : Int) * 1611124303441804491636409 * 23346373796062021807141445834781728539659997326847161826745152427040938407233007165216302321860549865 := rfl
  have hBridge23 : ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH1) = N3.frac (226785476085565980315356268373097661028754214108461491066040180085600866686649078057816266485049479445039428141317532428587) (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 + (226785476085565980315356268373097661028754214108461491066040180085600866686649078057816266485049479445039428141317532428587 : Int) * 1) * (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) = (37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372 : Int) * 1 * 37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH1)) = N3.frac (37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372) (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372 : Int) * 37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 = (37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372 : Int) * 37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P08LogY ^ 2) * q11EdgeS003G035082P08LogH1)) = q11EdgeS003G035082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 0 5 q11EdgeS003G035082P08LogH1 q11EdgeS003G035082P08LogH0 q11EdgeS003G035082P08LogH1_exact hBridge32
theorem q11EdgeS003G035082P08LogP0_exact : (q11EdgeS003G035082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P08LogP0 := by
  have hBridge1 : q11EdgeS003G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P08LogP1_exact : (q11EdgeS003G035082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P08LogP1 := by
  have hBridge1 : q11EdgeS003G035082P08LogP1 = N3.frac (28828333918614532538041) (1611124303441804491636409) := rfl
  have hBridge2 : q11EdgeS003G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt4 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge8 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge10 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28828333918614532538041 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1 * 1611124303441804491636409 := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogP0 * (q11EdgeS003G035082P08LogY ^ 2)) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28828333918614532538041 : Int) * 1611124303441804491636409 = (28828333918614532538041 : Int) * 1611124303441804491636409 := rfl
  have hBridge19 : (q11EdgeS003G035082P08LogP0 * (q11EdgeS003G035082P08LogY ^ 2)) = q11EdgeS003G035082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 0 q11EdgeS003G035082P08LogP0 q11EdgeS003G035082P08LogP1 q11EdgeS003G035082P08LogP0_exact hBridge19
theorem q11EdgeS003G035082P08LogP2_exact : (q11EdgeS003G035082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P08LogP2 := by
  have hBridge1 : q11EdgeS003G035082P08LogP2 = N3.frac (831072836523141129144621621389587113112117681) (2595721521140839716495148767925959790030654415281) := rfl
  have hBridge2 : q11EdgeS003G035082P08LogP1 = N3.frac (28828333918614532538041) (1611124303441804491636409) := rfl
  have hBridge3 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt4 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge8 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge10 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge9.trans hBridge8
  have hInt11 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2595721521140839716495148767925959790030654415281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28828333918614532538041 : Int) * (28828333918614532538041 : Int) * (2595721521140839716495148767925959790030654415281 : Int) = (831072836523141129144621621389587113112117681 : Int) * 1611124303441804491636409 * 1611124303441804491636409 := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogP1 * (q11EdgeS003G035082P08LogY ^ 2)) = N3.frac (831072836523141129144621621389587113112117681) (2595721521140839716495148767925959790030654415281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2595721521140839716495148767925959790030654415281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2595721521140839716495148767925959790030654415281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (831072836523141129144621621389587113112117681 : Int) * 2595721521140839716495148767925959790030654415281 = (831072836523141129144621621389587113112117681 : Int) * 2595721521140839716495148767925959790030654415281 := rfl
  have hBridge19 : (q11EdgeS003G035082P08LogP1 * (q11EdgeS003G035082P08LogY ^ 2)) = q11EdgeS003G035082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 1 q11EdgeS003G035082P08LogP1 q11EdgeS003G035082P08LogP2 q11EdgeS003G035082P08LogP1_exact hBridge19
theorem q11EdgeS003G035082P08LogP3_exact : (q11EdgeS003G035082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P08LogP3 := by
  have hBridge1 : q11EdgeS003G035082P08LogP3 = N3.frac (23958445241979259904746212815304467345282912221849659986697201202921) (4182030027676936580150279129412464890836931366421425966496743572745565929) := rfl
  have hBridge2 : q11EdgeS003G035082P08LogP2 = N3.frac (831072836523141129144621621389587113112117681) (2595721521140839716495148767925959790030654415281) := rfl
  have hBridge3 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt4 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge8 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge10 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge9.trans hBridge8
  have hInt11 : (2595721521140839716495148767925959790030654415281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4182030027676936580150279129412464890836931366421425966496743572745565929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (831072836523141129144621621389587113112117681 : Int) * (28828333918614532538041 : Int) * (4182030027676936580150279129412464890836931366421425966496743572745565929 : Int) = (23958445241979259904746212815304467345282912221849659986697201202921 : Int) * 2595721521140839716495148767925959790030654415281 * 1611124303441804491636409 := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogP2 * (q11EdgeS003G035082P08LogY ^ 2)) = N3.frac (23958445241979259904746212815304467345282912221849659986697201202921) (4182030027676936580150279129412464890836931366421425966496743572745565929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4182030027676936580150279129412464890836931366421425966496743572745565929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4182030027676936580150279129412464890836931366421425966496743572745565929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23958445241979259904746212815304467345282912221849659986697201202921 : Int) * 4182030027676936580150279129412464890836931366421425966496743572745565929 = (23958445241979259904746212815304467345282912221849659986697201202921 : Int) * 4182030027676936580150279129412464890836931366421425966496743572745565929 := rfl
  have hBridge19 : (q11EdgeS003G035082P08LogP2 * (q11EdgeS003G035082P08LogY ^ 2)) = q11EdgeS003G035082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 2 q11EdgeS003G035082P08LogP2 q11EdgeS003G035082P08LogP3 q11EdgeS003G035082P08LogP2_exact hBridge19
theorem q11EdgeS003G035082P08LogP4_exact : (q11EdgeS003G035082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P08LogP4 := by
  have hBridge1 : q11EdgeS003G035082P08LogP4 = N3.frac (690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761) (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961) := rfl
  have hBridge2 : q11EdgeS003G035082P08LogP3 = N3.frac (23958445241979259904746212815304467345282912221849659986697201202921) (4182030027676936580150279129412464890836931366421425966496743572745565929) := rfl
  have hBridge3 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt4 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge8 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge10 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge9.trans hBridge8
  have hInt11 : (4182030027676936580150279129412464890836931366421425966496743572745565929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23958445241979259904746212815304467345282912221849659986697201202921 : Int) * (28828333918614532538041 : Int) * (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 : Int) = (690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761 : Int) * 4182030027676936580150279129412464890836931366421425966496743572745565929 * 1611124303441804491636409 := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogP3 * (q11EdgeS003G035082P08LogY ^ 2)) = N3.frac (690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761) (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761 : Int) * 6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 = (690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761 : Int) * 6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 := rfl
  have hBridge19 : (q11EdgeS003G035082P08LogP3 * (q11EdgeS003G035082P08LogY ^ 2)) = q11EdgeS003G035082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 3 q11EdgeS003G035082P08LogP3 q11EdgeS003G035082P08LogP4 q11EdgeS003G035082P08LogP3_exact hBridge19
theorem q11EdgeS003G035082P08LogP5_exact : (q11EdgeS003G035082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P08LogP5 := by
  have hBridge1 : q11EdgeS003G035082P08LogP5 = N3.frac (19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201) (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049) := rfl
  have hBridge2 : q11EdgeS003G035082P08LogP4 = N3.frac (690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761) (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961) := rfl
  have hBridge3 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt4 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge8 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge10 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge9.trans hBridge8
  have hInt11 : (6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (690682059606619659926602531073034523530314569996827607228151444240995778326660280392817761 : Int) * (28828333918614532538041 : Int) * (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 : Int) = (19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201 : Int) * 6737770215313714807255828523746530603076478305006395909594560585004599828927274795156220006308961 * 1611124303441804491636409 := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogP4 * (q11EdgeS003G035082P08LogY ^ 2)) = N3.frac (19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201) (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201 : Int) * 10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 = (19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201 : Int) * 10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 := rfl
  have hBridge19 : (q11EdgeS003G035082P08LogP4 * (q11EdgeS003G035082P08LogY ^ 2)) = q11EdgeS003G035082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 4 q11EdgeS003G035082P08LogP4 q11EdgeS003G035082P08LogP5 q11EdgeS003G035082P08LogP4_exact hBridge19
theorem q11EdgeS003G035082P08LogP6_exact : (q11EdgeS003G035082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P08LogP6 := by
  have hBridge1 : q11EdgeS003G035082P08LogP6 = N3.frac (574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241) (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041) := rfl
  have hBridge2 : q11EdgeS003G035082P08LogP5 = N3.frac (19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201) (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049) := rfl
  have hBridge3 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hInt4 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge8 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge10 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge9.trans hBridge8
  have hInt11 : (10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19911213045936057878657142362696673443068463092329829809957372263241637346403408673427907385114100605134912946201 : Int) * (28828333918614532538041 : Int) * (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 : Int) = (574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241 : Int) * 10855385344898245839920439853705058421037752705925183346576779413300530421230159009455626823198081464261105121338930561049 * 1611124303441804491636409 := rfl
  have hBridge15 : (q11EdgeS003G035082P08LogP5 * (q11EdgeS003G035082P08LogY ^ 2)) = N3.frac (574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241) (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241 : Int) * 17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 = (574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241 : Int) * 17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 := rfl
  have hBridge19 : (q11EdgeS003G035082P08LogP5 * (q11EdgeS003G035082P08LogY ^ 2)) = q11EdgeS003G035082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08LogY ^ 2) 5 q11EdgeS003G035082P08LogP5 q11EdgeS003G035082P08LogP6 q11EdgeS003G035082P08LogP5_exact hBridge19
def q11EdgeS003G035082P08LogPositive : QI := ⟨((295927754213 : Rat) / 1099511627776), ((147963877117 : Rat) / 549755813888)⟩
theorem q11EdgeS003G035082P08LogPositive_exact : logPos q11EdgeS003G035082P08LogArgument q11EdgeS003G035082P08LogK = q11EdgeS003G035082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P08LogArgument q11EdgeS003G035082P08LogK q11EdgeS003G035082P08LogDown q11EdgeS003G035082P08LogUp q11EdgeS003G035082P08LogY q11EdgeS003G035082P08LogH0 q11EdgeS003G035082P08LogP6 q11EdgeS003G035082P08LogPositive
    q11EdgeS003G035082P08LogDown_exact q11EdgeS003G035082P08LogUp_exact q11EdgeS003G035082P08LogY_exact q11EdgeS003G035082P08LogH0_exact q11EdgeS003G035082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P08LogDown = N3.frac (719544900459) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G035082P08LogUp = N3.frac (1439089800919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082P08LogY = N3.frac (169789086571) (1269300714347) := rfl
  have hBridge7 : q11EdgeS003G035082P08LogH0 = N3.frac (37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372) (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785) := rfl
  have hBridge8 : q11EdgeS003G035082P08LogP6 = N3.frac (574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241) (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (719544900459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719544900458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1269300714347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269300714346 rfl
  have hInt15 : (0 : Int) * 1269300714347 ≤ (169789086571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169789086571 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G035082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169789086571 : Int) * (37840695696157987815639680361461125089924567340139221786954580847171938776249150045821563208866401753109768673580711926463372 : Int) * (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 : Int) = (6424937157461835705322808876634891539944262523974617531177800645905494833402478735795166012488766042032020681784379337838101654368577412 : Int) * 1269300714347 * 37613910220072421835324324093088027428895813126030760295888540667086337909562500967763746942381352273664729245439394394034785 := rfl
  have hBridge21 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0) = N3.frac (6424937157461835705322808876634891539944262523974617531177800645905494833402478735795166012488766042032020681784379337838101654368577412) (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6424937157461835705322808876634891539944262523974617531177800645905494833402478735795166012488766042032020681784379337838101654368577412 : Int) * (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 : Int) = (12849874314923671410645617753269783079888525047949235062355601291810989666804957471590332024977532084064041363568758675676203308737154824 : Int) * 1 * 47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) = N3.frac (12849874314923671410645617753269783079888525047949235062355601291810989666804957471590332024977532084064041363568758675676203308737154824) (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22199276374413277746198337795938521176325058721429324882404844490701623882391077594668878475280530903818769334923594821861375357757739027313699495361805939227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169789086571 : Int) * (574007098412918637691096981436252617065580662652739823096616194583568003214125841339550906833182919616088791720194169555566489418932241 : Int) * (22199276374413277746198337795938521176325058721429324882404844490701623882391077594668878475280530903818769334923594821861375357757739027313699495361805939227 : Int) = (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611 : Int) * 1269300714347 * 17489375152391558938584562116814249362968934871708505540100084642579736633958837419109150434819384890802513783045994992755054178021785330485633041 := rfl
  have hBridge31 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) = N3.frac (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611) (22199276374413277746198337795938521176325058721429324882404844490701623882391077594668878475280530903818769334923594821861375357757739027313699495361805939227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1269300714347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (169789086571 : Int) * (169789086571 : Int) * (1611124303441804491636409 : Int) = (28828333918614532538041 : Int) * 1269300714347 * 1269300714347 := rfl
  have hBridge36 : (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) = N3.frac (28828333918614532538041) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G035082P08LogY ^ 2) = (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogY) := pow_two q11EdgeS003G035082P08LogY
  have hBridge38 : (q11EdgeS003G035082P08LogY ^ 2) = N3.frac (28828333918614532538041) (1611124303441804491636409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1611124303441804491636409 - (28828333918614532538041 : Int) * 1) * (1611124303441804491636409 : Int) = (1582295969523189959098368 : Int) * 1 * 1611124303441804491636409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2)) = N3.frac (1582295969523189959098368) (1611124303441804491636409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22199276374413277746198337795938521176325058721429324882404844490701623882391077594668878475280530903818769334923594821861375357757739027313699495361805939227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1611124303441804491636409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21802058015341883560510146325800354474025394000034704129412363123072419107065084909346543966953684665621569341058791662722043040212392818008274911350807855104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1582295969523189959098368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611 : Int) * 1611124303441804491636409 * (21802058015341883560510146325800354474025394000034704129412363123072419107065084909346543966953684665621569341058791662722043040212392818008274911350807855104 : Int) = (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611 : Int) * 22199276374413277746198337795938521176325058721429324882404844490701623882391077594668878475280530903818769334923594821861375357757739027313699495361805939227 * (1582295969523189959098368 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))) = N3.frac (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611) (21802058015341883560510146325800354474025394000034704129412363123072419107065084909346543966953684665621569341058791662722043040212392818008274911350807855104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21802058015341883560510146325800354474025394000034704129412363123072419107065084909346543966953684665621569341058791662722043040212392818008274911350807855104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611 : Int) * (10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 : Int) = (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611 : Int) * 1 * 21802058015341883560510146325800354474025394000034704129412363123072419107065084909346543966953684665621569341058791662722043040212392818008274911350807855104 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2)))) = N3.frac (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611) (10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G035082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G035082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G035082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G035082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1439089800919 : Int) * 549755813888 - (719544900459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G035082P08LogUp - q11EdgeS003G035082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1439089800918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (719544900459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1439089800918 : Int) = (1 : Int) * 1099511627776 * (719544900459 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G035082P08LogUp - q11EdgeS003G035082P08LogDown) / q11EdgeS003G035082P08LogDown) = N3.frac (1) (1439089800918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12849874314923671410645617753269783079888525047949235062355601291810989666804957471590332024977532084064041363568758675676203308737154824 : Int) * 10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 - (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611 : Int) * 47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395) * (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 : Int) = (6287045249445852893129353396036106225375272740894799423468651601645124827623022096969292102915788984036306389361199852833826765047611801684377532426435267453 : Int) * 47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 * 10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) = N3.frac (6287045249445852893129353396036106225375272740894799423468651601645124827623022096969292102915788984036306389361199852833826765047611801684377532426435267453) (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G035082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6287045249445852893129353396036106225375272740894799423468651601645124827623022096969292102915788984036306389361199852833826765047611801684377532426435267453 : Int) * 1 + (0 : Int) * 23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040) * (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 : Int) = (6287045249445852893129353396036106225375272740894799423468651601645124827623022096969292102915788984036306389361199852833826765047611801684377532426435267453 : Int) * 23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) + ((q11EdgeS003G035082P08LogK : Rat) * L2.lo)) = N3.frac (6287045249445852893129353396036106225375272740894799423468651601645124827623022096969292102915788984036306389361199852833826765047611801684377532426435267453) (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12849874314923671410645617753269783079888525047949235062355601291810989666804957471590332024977532084064041363568758675676203308737154824 : Int) * 10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 + (97460140924799559279713048937036675516773187115529588334090592359310008991788818725289219526560850194174633941802835863599531266897641753532035611 : Int) * 47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395) * (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) = (44009316749044774479649460550644135045738009451766791577746448861538591564140454948538709282169199474050970231353637988090872431241268549797571979591007940501 : Int) * 47743363111721849013651485369781576140650585350308263184266849755824048619731909160626402813093987490254493466814565596243419796066560395 * 10901029007670941780255073162900177237012697000017352064706181561536209553532542454673271983476842332810784670529395831361021520106196409004137455675403927552 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) = N3.frac (44009316749044774479649460550644135045738009451766791577746448861538591564140454948538709282169199474050970231353637988090872431241268549797571979591007940501) (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1439089800918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((44009316749044774479649460550644135045738009451766791577746448861538591564140454948538709282169199474050970231353637988090872431241268549797571979591007940501 : Int) * 1439089800918 + (1 : Int) * 163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280) * (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) = (44009316749158398685040088089075183627392747092597920601603948120493389523032623190603921397913633461074408403804478462221166025302463204539351299465353965461 : Int) * 163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 * 1439089800918 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) + ((q11EdgeS003G035082P08LogUp - q11EdgeS003G035082P08LogDown) / q11EdgeS003G035082P08LogDown)) = N3.frac (44009316749158398685040088089075183627392747092597920601603948120493389523032623190603921397913633461074408403804478462221166025302463204539351299465353965461) (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G035082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((44009316749158398685040088089075183627392747092597920601603948120493389523032623190603921397913633461074408403804478462221166025302463204539351299465353965461 : Int) * 1 + (0 : Int) * 163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280) * (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Int) = (44009316749158398685040088089075183627392747092597920601603948120493389523032623190603921397913633461074408403804478462221166025302463204539351299465353965461 : Int) * 163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) + ((q11EdgeS003G035082P08LogUp - q11EdgeS003G035082P08LogDown) / q11EdgeS003G035082P08LogDown)) + ((q11EdgeS003G035082P08LogK : Rat) * L2.hi)) = N3.frac (44009316749158398685040088089075183627392747092597920601603948120493389523032623190603921397913633461074408403804478462221166025302463204539351299465353965461) (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (295927754213 : Int) * 23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 ≤ (6287045249445852893129353396036106225375272740894799423468651601645124827623022096969292102915788984036306389361199852833826765047611801684377532426435267453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10656782076817288865463828398004295983964671429345667481146528448556100252109580477288415171838306671863740060648569292859964392596019803558959500120983339008 rfl
  have hInt114 : (6287045249445852893129353396036106225375272740894799423468651601645124827623022096969292102915788984036306389361199852833826765047611801684377532426435267453 : Int) * 1099511627776 < ((295927754213 : Int)+1) * 23359347873580589529118013920500379793598636428608611567227531917577591900426876688585582821736090713165967151134419638630760400227563733580294547875865559040 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12702565796763300663654185522496083809633964999262944086081003469021491648317296211297167649897784041302227090485850345770796007631543930021335047754882220031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) + ((q11EdgeS003G035082P08LogK : Rat) * L2.lo))) = N3.frac (295927754213) 1099511627776 := root129_rdn_cert (295927754213 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((295927754234 : Int)-1) * 163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 < (44009316749158398685040088089075183627392747092597920601603948120493389523032623190603921397913633461074408403804478462221166025302463204539351299465353965461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143976653005383449601120088998187784814160703245272036959488698394750560839305717104285016384739346838672111460841222533900936002354320573339209645872692330495 rfl
  have hInt118 : (44009316749158398685040088089075183627392747092597920601603948120493389523032623190603921397913633461074408403804478462221166025302463204539351299465353965461 : Int) * 1099511627776 ≤ (295927754234 : Int) * 163515435115064126703826097443502658555190455000260280970592723423043143302988136820099079752152634992161770057940937470415322801592946135062061835131058913280 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19538782109680677102706008445314873741029751754988244011104025028292582463682419715814063367413288153489658597099714936514386799238625561722852189258366582784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) + ((q11EdgeS003G035082P08LogUp - q11EdgeS003G035082P08LogDown) / q11EdgeS003G035082P08LogDown)) + ((q11EdgeS003G035082P08LogK : Rat) * L2.hi))) = N3.frac (295927754234) 1099511627776 := root129_rup_cert (295927754234 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G035082P08LogPositive.lo = N3.frac (295927754213) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G035082P08LogPositive.hi = N3.frac (147963877117) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (295927754213 : Int) * 1099511627776 = (295927754213 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) + ((q11EdgeS003G035082P08LogK : Rat) * L2.lo))) = q11EdgeS003G035082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (295927754234 : Int) * 549755813888 = (147963877117 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P08LogY * q11EdgeS003G035082P08LogP6) / ((1 : Rat) - (q11EdgeS003G035082P08LogY ^ 2))))) + ((q11EdgeS003G035082P08LogUp - q11EdgeS003G035082P08LogDown) / q11EdgeS003G035082P08LogDown)) + ((q11EdgeS003G035082P08LogK : Rat) * L2.hi))) = q11EdgeS003G035082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G035082P08LogValue : QI := ⟨((295927754213 : Rat) / 1099511627776), ((147963877117 : Rat) / 549755813888)⟩
theorem q11EdgeS003G035082P08LogValue_exact : logI q11EdgeS003G035082P08LogArgument = q11EdgeS003G035082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P08LogArgument q11EdgeS003G035082P08LogK q11EdgeS003G035082P08LogPositive q11EdgeS003G035082P08LogValue q11EdgeS003G035082P08LogK_exact q11EdgeS003G035082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P08LogArgument = N3.frac (36005665975289087014240654460205539352127201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (36005665975289087014240654460205539352127201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36005665975289087014240654460205539352127200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P08LogPositive.lo = N3.frac (295927754213) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G035082P08LogPositive.hi = N3.frac (147963877117) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G035082P08LogValue.lo = N3.frac (295927754213) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G035082P08LogValue.hi = N3.frac (147963877117) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (295927754213 : Int) * 1099511627776 = (295927754213 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G035082P08LogPositive.lo = q11EdgeS003G035082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (147963877117 : Int) * 549755813888 = (147963877117 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G035082P08LogPositive.hi = q11EdgeS003G035082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P08AtanMagnitude : Rat := ((5439020378892218416399 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082P08AtanReduced : Rat := ((2534309233950000000000 : Rat) / 5439020378892218416399)
def q11EdgeS003G035082P08AtanRatio : Rat := ((-370401910992218416399 : Rat) / 13412349991734436832798)
def q11EdgeS003G035082P08AtanDown : Rat := ((-30364642165 : Rat) / 1099511627776)
def q11EdgeS003G035082P08AtanUp : Rat := ((-7591160541 : Rat) / 274877906944)
def q11EdgeS003G035082P08AtanIndex : Nat := 2
theorem q11EdgeS003G035082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P08AtanArgument = q11EdgeS003G035082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P08AtanArgument = N3.frac (5439020378892218416399) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (5439020378892218416399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5439020378892218416399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P08AtanMagnitude = N3.frac (5439020378892218416399) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5439020378892218416399 : Int) * 2534309233950000000000 = (5439020378892218416399 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082P08AtanArgument = q11EdgeS003G035082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P08AtanMagnitude = q11EdgeS003G035082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P08AtanMagnitude = N3.frac (5439020378892218416399) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (1 : Int) * 2534309233950000000000 < (5439020378892218416399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2904711144942218416398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2534309233950000000000 * (5439020378892218416399 : Int) = (2534309233950000000000 : Int) * 1 * (5439020378892218416399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P08AtanMagnitude) = N3.frac (2534309233950000000000) (5439020378892218416399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P08AtanReduced = N3.frac (2534309233950000000000) (5439020378892218416399) := rfl
  have hInt14 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2534309233950000000000 : Int) * 5439020378892218416399 = (2534309233950000000000 : Int) * 5439020378892218416399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P08AtanMagnitude) = q11EdgeS003G035082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P08AtanIndex_exact : atIdx q11EdgeS003G035082P08AtanReduced = q11EdgeS003G035082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P08AtanReduced = N3.frac (2534309233950000000000) (5439020378892218416399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5439020378892218416399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5439020378892218416398 rfl
  have hInt12 : (1 : Int) * 5439020378892218416399 ≤ (2534309233950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14835453492707781583601 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5439020378892218416399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5439020378892218416398 rfl
  have hInt24 : (3 : Int) * 5439020378892218416399 ≤ (2534309233950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3957412734923344750803 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (5439020378892218416399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5439020378892218416398 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2534309233950000000000 : Int) * 8 < (5 : Int) * 5439020378892218416399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6920628022861092081994 rfl
  have hBridge37 : q11EdgeS003G035082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G035082P08AtanIndex]
theorem q11EdgeS003G035082P08AtanRatio_exact : (q11EdgeS003G035082P08AtanReduced - (q11EdgeS003G035082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P08AtanReduced * ((q11EdgeS003G035082P08AtanIndex : Rat) / 4)) = q11EdgeS003G035082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P08AtanReduced = N3.frac (2534309233950000000000) (5439020378892218416399) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G035082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G035082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10878040757784436832798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2534309233950000000000 : Int) * 2 - (1 : Int) * 5439020378892218416399) * (10878040757784436832798 : Int) = (-370401910992218416399 : Int) * 5439020378892218416399 * 2 := rfl
  have hBridge16 : (q11EdgeS003G035082P08AtanReduced - ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-370401910992218416399) (10878040757784436832798) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2534309233950000000000 : Int) * (1 : Int) * (5439020378892218416399 : Int) = (1267154616975000000000 : Int) * 5439020378892218416399 * 2 := rfl
  have hBridge22 : (q11EdgeS003G035082P08AtanReduced * ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1267154616975000000000) (5439020378892218416399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5439020378892218416399 + (1267154616975000000000 : Int) * 1) * (5439020378892218416399 : Int) = (6706174995867218416399 : Int) * 1 * 5439020378892218416399 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P08AtanReduced * ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6706174995867218416399) (5439020378892218416399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10878040757784436832798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5439020378892218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13412349991734436832798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6706174995867218416399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-370401910992218416399 : Int) * 5439020378892218416399 * (13412349991734436832798 : Int) = (-370401910992218416399 : Int) * 10878040757784436832798 * (6706174995867218416399 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P08AtanReduced - ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P08AtanReduced * ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-370401910992218416399) (13412349991734436832798) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P08AtanRatio = N3.frac (-370401910992218416399) (13412349991734436832798) := rfl
  have hInt35 : (13412349991734436832798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13412349991734436832798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-370401910992218416399 : Int) * 13412349991734436832798 = (-370401910992218416399 : Int) * 13412349991734436832798 := rfl
  have hBridge38 : ((q11EdgeS003G035082P08AtanReduced - ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P08AtanReduced * ((q11EdgeS003G035082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P08AtanDown_exact : rdn q11EdgeS003G035082P08AtanRatio = q11EdgeS003G035082P08AtanDown := by
  have hBridge1 : q11EdgeS003G035082P08AtanRatio = N3.frac (-370401910992218416399) (13412349991734436832798) := rfl
  have hInt2 : 0 < (13412349991734436832798 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-30364642165 : Int) * 13412349991734436832798 ≤ (-370401910992218416399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4361743851517743429046 rfl
  have hInt4 : (-370401910992218416399 : Int) * 1099511627776 < ((-30364642165 : Int)+1) * 13412349991734436832798 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9050606140216693403751 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P08AtanRatio) = N3.frac (-30364642165) 1099511627776 := root129_rdn_cert (-30364642165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30364642165 : Int) * 1099511627776 = (-30364642165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P08AtanRatio) = q11EdgeS003G035082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P08AtanUp_exact : rup q11EdgeS003G035082P08AtanRatio = q11EdgeS003G035082P08AtanUp := by
  have hBridge1 : q11EdgeS003G035082P08AtanRatio = N3.frac (-370401910992218416399) (13412349991734436832798) := rfl
  have hInt2 : 0 < (13412349991734436832798 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-30364642164 : Int)-1) * 13412349991734436832798 < (-370401910992218416399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4361743851517743429045 rfl
  have hInt4 : (-370401910992218416399 : Int) * 1099511627776 ≤ (-30364642164 : Int) * 13412349991734436832798 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9050606140216693403752 rfl
  have hBridge5 : (rup q11EdgeS003G035082P08AtanRatio) = N3.frac (-30364642164) 1099511627776 := root129_rup_cert (-30364642164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P08AtanUp = N3.frac (-7591160541) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30364642164 : Int) * 274877906944 = (-7591160541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P08AtanRatio) = q11EdgeS003G035082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P08AtanH0 : Rat := ((162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963 : Rat) / (63 * 2 ^ 400))
def q11EdgeS003G035082P08AtanH1 : Rat := ((44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061 : Rat) / (63 * 2 ^ 320))
def q11EdgeS003G035082P08AtanH2 : Rat := ((111250762569734255853183238370052440312291851427998650699707424939485208263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G035082P08AtanH3 : Rat := ((13145717100256497456393533441786925099811729933709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G035082P08AtanH4 : Rat := ((1208171446574240405343901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G035082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P08AtanP1 : Rat := ((922011493808495887225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082P08AtanP2 : Rat := ((850105194714974049783029353509739918200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082P08AtanP3 : Rat := ((783806760473515486732371545664521727935931472627738234924515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082P08AtanP4 : Rat := ((722678842081383943102723544809329804445530082056040547114901420098429866137750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082P08AtanP5 : Rat := ((666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082P08AtanP6 : Rat := ((614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082P08AtanH6_exact : hsum (-q11EdgeS003G035082P08AtanDown ^ 2) 6 0 = q11EdgeS003G035082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge8 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (-922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P08AtanH5_exact : hsum (-q11EdgeS003G035082P08AtanDown ^ 2) 5 1 = q11EdgeS003G035082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge8 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (-922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-922011493808495887225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH6)) = q11EdgeS003G035082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P08AtanDown ^ 2) 5 0 q11EdgeS003G035082P08AtanH6 q11EdgeS003G035082P08AtanH5 q11EdgeS003G035082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b44981cd4aefef55 : q11EdgeS003G035082P08AtanH4 = N3.frac (1208171446574240405343901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanH4_exact : hsum (-q11EdgeS003G035082P08AtanDown ^ 2) 4 2 = q11EdgeS003G035082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge8 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (-922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P08AtanH4 = N3.frac (1208171446574240405343901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b44981cd4aefef55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-922011493808495887225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-83819226709863262475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH5) = N3.frac (-83819226709863262475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-83819226709863262475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208171446574240405343901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH5)) = N3.frac (1208171446574240405343901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208171446574240405343901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208171446574240405343901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH5)) = q11EdgeS003G035082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P08AtanDown ^ 2) 4 1 q11EdgeS003G035082P08AtanH5 q11EdgeS003G035082P08AtanH4 q11EdgeS003G035082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_69278170cf29da9c : q11EdgeS003G035082P08AtanH3 = N3.frac (13145717100256497456393533441786925099811729933709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanH3_exact : hsum (-q11EdgeS003G035082P08AtanDown ^ 2) 3 3 = q11EdgeS003G035082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge8 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (-922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P08AtanH3 = N3.frac (13145717100256497456393533441786925099811729933709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69278170cf29da9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P08AtanH4 = N3.frac (1208171446574240405343901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b44981cd4aefef55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-922011493808495887225 : Int) * (1208171446574240405343901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1113947960232686777090007522803153870237564725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH4) = N3.frac (-1113947960232686777090007522803153870237564725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1113947960232686777090007522803153870237564725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13145717100256497456393533441786925099811729933709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH4)) = N3.frac (13145717100256497456393533441786925099811729933709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13145717100256497456393533441786925099811729933709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13145717100256497456393533441786925099811729933709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH4)) = q11EdgeS003G035082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P08AtanDown ^ 2) 3 2 q11EdgeS003G035082P08AtanH4 q11EdgeS003G035082P08AtanH3 q11EdgeS003G035082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5cdff91058f42aad : q11EdgeS003G035082P08AtanH2 = N3.frac (111250762569734255853183238370052440312291851427998650699707424939485208263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanH2_exact : hsum (-q11EdgeS003G035082P08AtanDown ^ 2) 2 4 = q11EdgeS003G035082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge8 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (-922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P08AtanH2 = N3.frac (111250762569734255853183238370052440312291851427998650699707424939485208263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5cdff91058f42aad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P08AtanH3 = N3.frac (13145717100256497456393533441786925099811729933709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69278170cf29da9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-922011493808495887225 : Int) * (13145717100256497456393533441786925099811729933709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-12120502260791382112900835350285236967926815033068732390753148389967525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH3) = N3.frac (-12120502260791382112900835350285236967926815033068732390753148389967525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-12120502260791382112900835350285236967926815033068732390753148389967525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111250762569734255853183238370052440312291851427998650699707424939485208263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH3)) = N3.frac (111250762569734255853183238370052440312291851427998650699707424939485208263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111250762569734255853183238370052440312291851427998650699707424939485208263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111250762569734255853183238370052440312291851427998650699707424939485208263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH3)) = q11EdgeS003G035082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P08AtanDown ^ 2) 2 3 q11EdgeS003G035082P08AtanH3 q11EdgeS003G035082P08AtanH2 q11EdgeS003G035082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ab05cecbc9a101f5 : q11EdgeS003G035082P08AtanH1 = N3.frac (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanH1_exact : hsum (-q11EdgeS003G035082P08AtanDown ^ 2) 1 5 = q11EdgeS003G035082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge8 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (-922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P08AtanH1 = N3.frac (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab05cecbc9a101f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P08AtanH2 = N3.frac (111250762569734255853183238370052440312291851427998650699707424939485208263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5cdff91058f42aad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-922011493808495887225 : Int) * (111250762569734255853183238370052440312291851427998650699707424939485208263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-20514896356850996368142516906128293725424761357385194885408077967040602619270750409671617228035 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH2) = N3.frac (-20514896356850996368142516906128293725424761357385194885408077967040602619270750409671617228035) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-20514896356850996368142516906128293725424761357385194885408077967040602619270750409671617228035 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH2)) = N3.frac (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH2)) = q11EdgeS003G035082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P08AtanDown ^ 2) 1 4 q11EdgeS003G035082P08AtanH2 q11EdgeS003G035082P08AtanH1 q11EdgeS003G035082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d44b20635accca3b : q11EdgeS003G035082P08AtanH0 = N3.frac (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanH0_exact : hsum (-q11EdgeS003G035082P08AtanDown ^ 2) 0 6 = q11EdgeS003G035082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge8 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (-922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P08AtanH0 = N3.frac (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d44b20635accca3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P08AtanH1 = N3.frac (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab05cecbc9a101f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-922011493808495887225 : Int) * (44835212857982260733927313312654466112931370208132322974002465686299573638774180800072532208440061 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-41338581582410106385339693716267162929276885651968949048777088946172713640332017445546762897171610115836208751428120725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH1) = N3.frac (-41338581582410106385339693716267162929276885651968949048777088946172713640332017445546762897171610115836208751428120725) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-41338581582410106385339693716267162929276885651968949048777088946172713640332017445546762897171610115836208751428120725 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH1)) = N3.frac (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P08AtanDown ^ 2)) * q11EdgeS003G035082P08AtanH1)) = q11EdgeS003G035082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P08AtanDown ^ 2) 0 5 q11EdgeS003G035082P08AtanH1 q11EdgeS003G035082P08AtanH0 q11EdgeS003G035082P08AtanH1_exact hBridge33
theorem q11EdgeS003G035082P08AtanP0_exact : (q11EdgeS003G035082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eccfd359876299c7 : q11EdgeS003G035082P08AtanP1 = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanP1_exact : (q11EdgeS003G035082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P08AtanP1 = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eccfd359876299c7
  have hBridge2 : q11EdgeS003G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge10 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (922011493808495887225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08AtanP0 * (q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (922011493808495887225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (922011493808495887225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P08AtanP0 * (q11EdgeS003G035082P08AtanDown ^ 2)) = q11EdgeS003G035082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08AtanDown ^ 2) 0 q11EdgeS003G035082P08AtanP0 q11EdgeS003G035082P08AtanP1 q11EdgeS003G035082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca49c755fa8638f1 : q11EdgeS003G035082P08AtanP2 = N3.frac (850105194714974049783029353509739918200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanP2_exact : (q11EdgeS003G035082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P08AtanP2 = N3.frac (850105194714974049783029353509739918200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca49c755fa8638f1
  have hBridge2 : q11EdgeS003G035082P08AtanP1 = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eccfd359876299c7
  have hBridge3 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge10 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (922011493808495887225 : Int) * (922011493808495887225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (850105194714974049783029353509739918200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08AtanP1 * (q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (850105194714974049783029353509739918200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (850105194714974049783029353509739918200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (850105194714974049783029353509739918200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P08AtanP1 * (q11EdgeS003G035082P08AtanDown ^ 2)) = q11EdgeS003G035082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08AtanDown ^ 2) 1 q11EdgeS003G035082P08AtanP1 q11EdgeS003G035082P08AtanP2 q11EdgeS003G035082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5423dea8dcf7134d : q11EdgeS003G035082P08AtanP3 = N3.frac (783806760473515486732371545664521727935931472627738234924515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanP3_exact : (q11EdgeS003G035082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P08AtanP3 = N3.frac (783806760473515486732371545664521727935931472627738234924515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5423dea8dcf7134d
  have hBridge2 : q11EdgeS003G035082P08AtanP2 = N3.frac (850105194714974049783029353509739918200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca49c755fa8638f1
  have hBridge3 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge10 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (850105194714974049783029353509739918200625 : Int) * (922011493808495887225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (783806760473515486732371545664521727935931472627738234924515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08AtanP2 * (q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (783806760473515486732371545664521727935931472627738234924515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (783806760473515486732371545664521727935931472627738234924515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (783806760473515486732371545664521727935931472627738234924515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P08AtanP2 * (q11EdgeS003G035082P08AtanDown ^ 2)) = q11EdgeS003G035082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08AtanDown ^ 2) 2 q11EdgeS003G035082P08AtanP2 q11EdgeS003G035082P08AtanP3 q11EdgeS003G035082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_38c97048f9215d17 : q11EdgeS003G035082P08AtanP4 = N3.frac (722678842081383943102723544809329804445530082056040547114901420098429866137750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanP4_exact : (q11EdgeS003G035082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P08AtanP4 = N3.frac (722678842081383943102723544809329804445530082056040547114901420098429866137750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38c97048f9215d17
  have hBridge2 : q11EdgeS003G035082P08AtanP3 = N3.frac (783806760473515486732371545664521727935931472627738234924515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5423dea8dcf7134d
  have hBridge3 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge10 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (783806760473515486732371545664521727935931472627738234924515625 : Int) * (922011493808495887225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (722678842081383943102723544809329804445530082056040547114901420098429866137750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08AtanP3 * (q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (722678842081383943102723544809329804445530082056040547114901420098429866137750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (722678842081383943102723544809329804445530082056040547114901420098429866137750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (722678842081383943102723544809329804445530082056040547114901420098429866137750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P08AtanP3 * (q11EdgeS003G035082P08AtanDown ^ 2)) = q11EdgeS003G035082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08AtanDown ^ 2) 3 q11EdgeS003G035082P08AtanP3 q11EdgeS003G035082P08AtanP4 q11EdgeS003G035082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_63064293401c9dcd : q11EdgeS003G035082P08AtanP5 = N3.frac (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanP5_exact : (q11EdgeS003G035082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P08AtanP5 = N3.frac (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63064293401c9dcd
  have hBridge2 : q11EdgeS003G035082P08AtanP4 = N3.frac (722678842081383943102723544809329804445530082056040547114901420098429866137750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38c97048f9215d17
  have hBridge3 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge10 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (722678842081383943102723544809329804445530082056040547114901420098429866137750390625 : Int) * (922011493808495887225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08AtanP4 * (q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P08AtanP4 * (q11EdgeS003G035082P08AtanDown ^ 2)) = q11EdgeS003G035082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08AtanDown ^ 2) 4 q11EdgeS003G035082P08AtanP4 q11EdgeS003G035082P08AtanP5 q11EdgeS003G035082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_219f923e8aa4aade : q11EdgeS003G035082P08AtanP6 = N3.frac (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanP6_exact : (q11EdgeS003G035082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P08AtanP6 = N3.frac (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_219f923e8aa4aade
  have hBridge2 : q11EdgeS003G035082P08AtanP5 = N3.frac (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63064293401c9dcd
  have hBridge3 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30364642165 : Int) * (-30364642165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (922011493808495887225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P08AtanDown ^ 2) = (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanDown) := pow_two q11EdgeS003G035082P08AtanDown
  have hBridge10 : (q11EdgeS003G035082P08AtanDown ^ 2) = N3.frac (922011493808495887225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (666318198731250908493693364650607965000737371835727047391272655203010165494349882773967939258949697265625 : Int) * (922011493808495887225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P08AtanP5 * (q11EdgeS003G035082P08AtanDown ^ 2)) = N3.frac (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P08AtanP5 * (q11EdgeS003G035082P08AtanDown ^ 2)) = q11EdgeS003G035082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P08AtanDown ^ 2) 5 q11EdgeS003G035082P08AtanP5 q11EdgeS003G035082P08AtanP6 q11EdgeS003G035082P08AtanP5_exact hBridge19
def q11EdgeS003G035082P08AtanSeries : QI := ⟨((-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895 : Rat) / (63 * 2 ^ 520)), ((-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057 : Rat) / (63 * 2 ^ 520))⟩
def q11EdgeS003G035082P08AtanShifted : QI := ⟨((44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741 : Rat) / (30040740966796875 * 2 ^ 520)), ((8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967 : Rat) / (6008148193359375 * 2 ^ 520))⟩
def q11EdgeS003G035082P08AtanPositive : QI := ⟨((23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057 : Rat) / (6008148193359375 * 2 ^ 520)), ((117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099 : Rat) / (30040740966796875 * 2 ^ 520))⟩
def q11EdgeS003G035082P08AtanValue : QI := ⟨((1247679815185 : Rat) / 1099511627776), ((1247679815187 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1203ee8be0f5228e : q11EdgeS003G035082P08AtanSeries.lo = N3.frac (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61e154e33767d04b : q11EdgeS003G035082P08AtanSeries.hi = N3.frac (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanSeries_exact : atser q11EdgeS003G035082P08AtanRatio = q11EdgeS003G035082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P08AtanRatio q11EdgeS003G035082P08AtanDown q11EdgeS003G035082P08AtanUp q11EdgeS003G035082P08AtanH0 q11EdgeS003G035082P08AtanP6 q11EdgeS003G035082P08AtanSeries
    q11EdgeS003G035082P08AtanDown_exact q11EdgeS003G035082P08AtanUp_exact q11EdgeS003G035082P08AtanH0_exact q11EdgeS003G035082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P08AtanDown = N3.frac (-30364642165) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P08AtanUp = N3.frac (-7591160541) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G035082P08AtanH0 = N3.frac (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d44b20635accca3b
  have hBridge7 : q11EdgeS003G035082P08AtanP6 = N3.frac (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_219f923e8aa4aade
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30364642165 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30364642164 rfl
  have hBridge11 : q11EdgeS003G035082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-30364642165 : Int) * (162640403737892831041937568142473480919842188062589112359282762373114627473420663244222110493751511770346063625531663961963 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (-4938517661072244265707238364916510986132963088791153020214599995512351879757696487927772388923856123334343880205591534082032665969895 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanH0) = N3.frac (-4938517661072244265707238364916510986132963088791153020214599995512351879757696487927772388923856123334343880205591534082032665969895) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G035082P08AtanDown) = N3.frac (30364642165) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30364642165) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30364642165 : Int) * (614353037763986879155263172822396378338310349106077754927249922127338227871861834722849650408191477172646368340541640869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18654610154684193309304663719154619126034751061322278655032509492920740853254314083679701583740080389150172900747331787273394669189453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G035082P08AtanDown) * q11EdgeS003G035082P08AtanP6) = N3.frac (18654610154684193309304663719154619126034751061322278655032509492920740853254314083679701583740080389150172900747331787273394669189453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18654610154684193309304663719154619126034751061322278655032509492920740853254314083679701583740080389150172900747331787273394669189453125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1434970011898784100715743363011893778925750081640175281156346884070826219481101083359977044903083106857705607749794752867184205322265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G035082P08AtanDown) * q11EdgeS003G035082P08AtanP6) / (13 : Rat)) = N3.frac (1434970011898784100715743363011893778925750081640175281156346884070826219481101083359977044903083106857705607749794752867184205322265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt33 : ((-4938517661072244265707238364916510986132963088791153020214599995512351879757696487927772388923856123334343880205591534082032665969895 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1434970011898784100715743363011893778925750081640175281156346884070826219481101083359977044903083106857705607749794752867184205322265625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanH0) - (((-q11EdgeS003G035082P08AtanDown) * q11EdgeS003G035082P08AtanP6) / (13 : Rat))) = N3.frac (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt38 : ((-4938517661072244265707238364916510986132963088791153020214599995512351879757696487927772388923856123334343880205591534082032665969895 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1434970011898784100715743363011893778925750081640175281156346884070826219481101083359977044903083106857705607749794752867184205322265625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (-5970301511093084351294481738968520120818018699095975696424562981701121451324638803608794709855568714411617164876811324662023599326468065686380367705383837145 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanH0) + (((-q11EdgeS003G035082P08AtanDown) * q11EdgeS003G035082P08AtanP6) / (13 : Rat))) = N3.frac (-5970301511093084351294481738968520120818018699095975696424562981701121451324638803608794709855568714411617164876811324662023599326468065686380367705383837145) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7591160541 : Int) * 1099511627776 - (-30364642165 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G035082P08AtanUp - q11EdgeS003G035082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt48 : ((-5970301511093084351294481738968520120818018699095975696424562981701121451324638803608794709855568714411617164876811324662023599326468065686380367705383837145 : Int) * 1099511627776 + (1 : Int) * ((63 * 2 ^ 520 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057 : Int) * ((63 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanH0) + (((-q11EdgeS003G035082P08AtanDown) * q11EdgeS003G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P08AtanUp - q11EdgeS003G035082P08AtanDown)) = N3.frac (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G035082P08AtanSeries.lo = N3.frac (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1203ee8be0f5228e
  have hBridge53 : q11EdgeS003G035082P08AtanSeries.hi = N3.frac (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61e154e33767d04b
  have hInt54 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt55 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt56 : (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanH0) - (((-q11EdgeS003G035082P08AtanDown) * q11EdgeS003G035082P08AtanP6) / (13 : Rat))) = q11EdgeS003G035082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt59 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt60 : (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G035082P08AtanDown * q11EdgeS003G035082P08AtanH0) + (((-q11EdgeS003G035082P08AtanDown) * q11EdgeS003G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P08AtanUp - q11EdgeS003G035082P08AtanDown)) = q11EdgeS003G035082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aa560f5747c7df01 : q11EdgeS003G035082P08AtanShifted.lo = N3.frac (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86342e594cdd4ca9 : q11EdgeS003G035082P08AtanShifted.hi = N3.frac (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanShifted_exact : atanS q11EdgeS003G035082P08AtanReduced = q11EdgeS003G035082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P08AtanReduced q11EdgeS003G035082P08AtanRatio q11EdgeS003G035082P08AtanIndex q11EdgeS003G035082P08AtanSeries q11EdgeS003G035082P08AtanShifted
    q11EdgeS003G035082P08AtanIndex_exact q11EdgeS003G035082P08AtanRatio_exact q11EdgeS003G035082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P08AtanSeries.lo = N3.frac (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1203ee8be0f5228e
  have hBridge9 : q11EdgeS003G035082P08AtanSeries.hi = N3.frac (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61e154e33767d04b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt12 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt13 : ((463647609000806116214 : Int) * ((63 * 2 ^ 520 : Nat) : Int) + (-5970301511093084351475287960467766917508202362835474312569207491987783536750338511001718813510187450914974272534599796126094505902942204547645577575989305895 : Int) * 1000000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741 : Int) * 1000000000000000000000 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G035082P08AtanSeries.lo) = N3.frac (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt17 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt18 : ((463647609000806116215 : Int) * ((63 * 2 ^ 520 : Nat) : Int) + (-5970301510896414192624574228391479495341049221833814013436669799196994562868240384063149475787989429918617170693742228001374982084054843218585205731087556057 : Int) * 1000000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967 : Int) * 1000000000000000000000 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G035082P08AtanSeries.hi) = N3.frac (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P08AtanShifted.lo = N3.frac (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa560f5747c7df01
  have hBridge21 : q11EdgeS003G035082P08AtanShifted.hi = N3.frac (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86342e594cdd4ca9
  have hInt22 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt23 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt24 : (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G035082P08AtanSeries.lo) = q11EdgeS003G035082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt27 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt28 : (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G035082P08AtanSeries.hi) = q11EdgeS003G035082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d668cedbffe6fd4b : q11EdgeS003G035082P08AtanPositive.lo = N3.frac (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00554822bf7462cf : q11EdgeS003G035082P08AtanPositive.hi = N3.frac (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P08AtanPositive_exact : atanP q11EdgeS003G035082P08AtanMagnitude = q11EdgeS003G035082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P08AtanMagnitude q11EdgeS003G035082P08AtanReduced q11EdgeS003G035082P08AtanShifted q11EdgeS003G035082P08AtanPositive
    q11EdgeS003G035082P08AtanReduced_exact q11EdgeS003G035082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P08AtanMagnitude = N3.frac (5439020378892218416399) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (1 : Int) * 2534309233950000000000 < (5439020378892218416399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2904711144942218416398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P08AtanShifted.lo = N3.frac (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa560f5747c7df01
  have hBridge24 : q11EdgeS003G035082P08AtanShifted.hi = N3.frac (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86342e594cdd4ca9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt32 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) - (8992135969449137085021225193107307978846043932441299421709207837811649140297938761083187843076852957369675339724004501039092614419790404791148860353526467454411441222574967 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057 : Int) * 100000000000000000000 * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P08AtanShifted.hi) = N3.frac (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt42 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt43 : ((314159265358979323847 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) - (44960679847151905785353282653096429864919476799422719783165463577588355538889165219074599175177725543799604968901960396866403300738688672344974212395525392177902809153965741 : Int) * 200000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099 : Int) * 200000000000000000000 * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P08AtanShifted.lo) = N3.frac (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P08AtanPositive.lo = N3.frac (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d668cedbffe6fd4b
  have hBridge46 : q11EdgeS003G035082P08AtanPositive.hi = N3.frac (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00554822bf7462cf
  have hInt47 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P08AtanShifted.hi) = q11EdgeS003G035082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt52 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt53 : (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P08AtanShifted.lo) = q11EdgeS003G035082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P08AtanValue_exact : atanI q11EdgeS003G035082P08AtanArgument = q11EdgeS003G035082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P08AtanArgument q11EdgeS003G035082P08AtanMagnitude q11EdgeS003G035082P08AtanPositive q11EdgeS003G035082P08AtanValue
    q11EdgeS003G035082P08AtanMagnitude_exact q11EdgeS003G035082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P08AtanArgument = N3.frac (5439020378892218416399) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (5439020378892218416399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5439020378892218416399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P08AtanPositive.lo = N3.frac (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d668cedbffe6fd4b
  have hBridge10 : q11EdgeS003G035082P08AtanPositive.hi = N3.frac (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00554822bf7462cf
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1247679815185 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) ≤ (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10498193478985636378005850546676050937056297283617417706099010239737266076708756142404786016528284085042112128540235350498824017706575554685200400258005524993574632771551232 rfl
  have hInt13 : (23401392671754355124731178482228913639237078884246709750161816395296906320100245368439337957902010471283019521811454372261927267342072665708296974581599328550462572388818057 : Int) * 1099511627776 < ((1247679815185 : Int)+1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10124167350760057403077244543337823721908547606453890467645725379268376840640693553359815565124912105008473981463393096859244698532502421550769323555063275006425367228448767 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P08AtanPositive.lo) = N3.frac (1247679815185) 1099511627776 := root129_rdn_cert (1247679815185 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((30040740966796875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt16 : ((1247679815187 : Int)-1) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) < (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52490968169958479882357650357436689742056193940428673826918337567189821152075015366425644198752463423805460370724025907448952746456981953656740114268115120314685938754125823 rfl
  have hInt17 : (117006963358865555263924294744328320570023214661267672942663778710206204467445373819013170902650327841857984378316663874389960760820717391336206680186080537252366501998326099 : Int) * 1099511627776 ≤ (1247679815187 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50620835978769989023057825092632683552768030509927867041805340527838393434672233112397363709513517526447470179294116329341390834738407927523108504797228879685314061245874176 rfl
  have hBridge18 : (rup q11EdgeS003G035082P08AtanPositive.hi) = N3.frac (1247679815187) 1099511627776 := root129_rup_cert (1247679815187 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P08AtanValue.lo = N3.frac (1247679815185) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082P08AtanValue.hi = N3.frac (1247679815187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1247679815185 : Int) * 1099511627776 = (1247679815185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P08AtanPositive.lo) = q11EdgeS003G035082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1247679815187 : Int) * 1099511627776 = (1247679815187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P08AtanPositive.hi) = q11EdgeS003G035082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P08 : EV := ⟨⟨((-191944723755 : Rat) / 549755813888), ((-383889447497 : Rat) / 1099511627776)⟩, ⟨((295927754213 : Rat) / 2199023255552), ((147963877117 : Rat) / 1099511627776)⟩, ⟨((1247679815185 : Rat) / 1099511627776), ((1247679815187 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082P08AtU_exact : edge q11EdgeS003G035082P08U q11EdgeS003G035082Y = q11EdgeS003G035082P08 := by
  refine q11Edge082_exact q11EdgeS003G035082P08U q11EdgeS003G035082Y q11EdgeS003G035082P08LogArgument q11EdgeS003G035082P08AtanArgument q11EdgeS003G035082P08LogValue q11EdgeS003G035082P08AtanValue q11EdgeS003G035082P08
    q11EdgeS003G035082P08LogArgument_exact q11EdgeS003G035082P08AtanArgument_exact q11EdgeS003G035082P08LogValue_exact q11EdgeS003G035082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P08U = N3.frac (5439020378892218416399) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (5439020378892218416399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5439020378892218416399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P08LogValue.lo = N3.frac (295927754213) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G035082P08LogValue.hi = N3.frac (147963877117) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (295927754213 : Int) * (2199023255552 : Int) = (295927754213 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.lo) = N3.frac (295927754213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (147963877117 : Int) * (1099511627776 : Int) = (147963877117 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.hi) = N3.frac (147963877117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P08AtanValue.lo = N3.frac (1247679815185) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082P08AtanValue.hi = N3.frac (1247679815187) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((295927754213 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1903095501339 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1903095501339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5439020378892218416399 : Int) * (-1903095501339 : Int) * (11533768015366360030460520693760000 : Int) = (-10350975214760924140602743564058261 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10350975214760924140602743564058261) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1247679815185 : Int) * (9010756262004968773797281792 : Int) = (4940635119744335824266796875 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.lo) = N3.frac (4940635119744335824266796875) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10350975214760924140602743564058261 : Int) * 9010756262004968773797281792 + (4940635119744335824266796875 : Int) * 11533768015366360030460520693760000) * (11533768015366360030460520693760000 : Int) = (-4026962261488174285541243564058261 : Int) * 11533768015366360030460520693760000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.lo)) = N3.frac (-4026962261488174285541243564058261) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((147963877117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-951547750659 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.hi) - (1 : Rat)) = N3.frac (-951547750659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5439020378892218416399 : Int) * (-951547750659 : Int) * (5766884007683180015230260346880000 : Int) = (-5175487607323352356323003488656941 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5175487607323352356323003488656941) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1247679815187 : Int) * (9010756262004968773797281792 : Int) = (4940635119752255540622890625 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.hi) = N3.frac (4940635119752255540622890625) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5175487607323352356323003488656941 : Int) * 9010756262004968773797281792 + (4940635119752255540622890625 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (-2013481130681908810324353488656941 : Int) * 5766884007683180015230260346880000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.hi)) = N3.frac (-2013481130681908810324353488656941) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11533768015366360030460520693760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-383889447510 : Int) * 11533768015366360030460520693760000 ≤ (-4026962261488174285541243564058261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6116477463397527693466023927742464 rfl
  have hInt80 : (-4026962261488174285541243564058261 : Int) * 1099511627776 < ((-383889447510 : Int)+1) * 11533768015366360030460520693760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5417290551968832336994496766017535 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.lo))) = N3.frac (-383889447510) 1099511627776 := root129_rdn_cert (-383889447510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-383889447497 : Int)-1) * 5766884007683180015230260346880000 < (-2013481130681908810324353488656941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2221430159894330966443477155446783 rfl
  have hInt84 : (-2013481130681908810324353488656941 : Int) * 1099511627776 ≤ (-383889447497 : Int) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3545453847788849048786783191433216 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.hi))) = N3.frac (-383889447497) 1099511627776 := root129_rup_cert (-383889447497 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P08.g.lo = N3.frac (-191944723755) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-383889447510 : Int) * 549755813888 = (-191944723755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.lo))) = q11EdgeS003G035082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P08.g.hi = N3.frac (-383889447497) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-383889447497 : Int) * 1099511627776 = (-383889447497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P08AtanValue.hi))) = q11EdgeS003G035082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P08.l.lo = N3.frac (295927754213) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (295927754213 : Int) * 2199023255552 = (295927754213 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.lo) = q11EdgeS003G035082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P08.l.hi = N3.frac (147963877117) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (147963877117 : Int) * 1099511627776 = (147963877117 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P08LogValue.hi) = q11EdgeS003G035082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P08.a.lo = N3.frac (1247679815185) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1247679815185 : Int) * 1099511627776 = (1247679815185 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082P08AtanValue.lo = q11EdgeS003G035082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P08.a.hi = N3.frac (1247679815187) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1247679815187 : Int) * 1099511627776 = (1247679815187 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082P08AtanValue.hi = q11EdgeS003G035082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P08_exact : edge (q11EdgeS003G035082X - pinnedEdge 8) q11EdgeS003G035082Y = q11EdgeS003G035082P08 := by
  rw [q11EdgeS003G035082P08U_exact]
  exact q11EdgeS003G035082P08AtU_exact

end Li2Lean.P0.Q11Data
end
