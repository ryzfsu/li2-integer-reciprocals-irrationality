/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082E2U : Rat := ((2022126100500647288801 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082E2LogArgument : Rat := ((4209400710732417374430627319983791900017601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082E2AtanArgument : Rat := ((2022126100500647288801 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082E2U_exact : q11EdgeS000G039082X - 2 = q11EdgeS000G039082E2U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 1 - (2 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (2022126100500647288801 : Int) * 5004592084224422245000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082X - (2 : Rat)) = N3.frac (2022126100500647288801) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082E2U = N3.frac (2022126100500647288801) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2022126100500647288801 : Int) * 5004592084224422245000 = (2022126100500647288801 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X - (2 : Rat)) = q11EdgeS000G039082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082E2LogArgument_exact : q11EdgeS000G039082E2U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082E2LogArgument := by
  have hBridge1 : q11EdgeS000G039082E2U = N3.frac (2022126100500647288801) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2022126100500647288801 : Int) * (2022126100500647288801 : Int) * (25045941929481746637651382504050840025000000 : Int) = (4088993966325953899408127319983791900017601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082E2U * q11EdgeS000G039082E2U) = N3.frac (4088993966325953899408127319983791900017601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2U ^ 2) = (q11EdgeS000G039082E2U * q11EdgeS000G039082E2U) := pow_two q11EdgeS000G039082E2U
  have hBridge8 : (q11EdgeS000G039082E2U ^ 2) = N3.frac (4088993966325953899408127319983791900017601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4088993966325953899408127319983791900017601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (4209400710732417374430627319983791900017601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082E2U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (4209400710732417374430627319983791900017601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082E2LogArgument = N3.frac (4209400710732417374430627319983791900017601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4209400710732417374430627319983791900017601 : Int) * 25045941929481746637651382504050840025000000 = (4209400710732417374430627319983791900017601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082E2U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082E2AtanArgument_exact : q11EdgeS000G039082E2U / q11EdgeS000G039082Y = q11EdgeS000G039082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G039082E2U = N3.frac (2022126100500647288801) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2022126100500647288801 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (2022126100500647288801 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082E2U / q11EdgeS000G039082Y) = N3.frac (2022126100500647288801) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082E2AtanArgument = N3.frac (2022126100500647288801) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2022126100500647288801 : Int) * 346996749850000000000 = (2022126100500647288801 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082E2U / q11EdgeS000G039082Y) = q11EdgeS000G039082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082E2LogK : Int := -2
def q11EdgeS000G039082E2LogDown : Rat := ((739167253593 : Rat) / 1099511627776)
def q11EdgeS000G039082E2LogUp : Rat := ((369583626797 : Rat) / 549755813888)
def q11EdgeS000G039082E2LogY : Rat := ((-360344374183 : Rat) / 1838678881369)
theorem q11EdgeS000G039082E2LogK_exact : logRed q11EdgeS000G039082E2LogArgument = q11EdgeS000G039082E2LogK := by
  have hBridge1 : q11EdgeS000G039082E2LogArgument = N3.frac (4209400710732417374430627319983791900017601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3880535478460725158287979370935316666257599 : Int) * 4209400710732417374430627319983791900017601 + (652190636193531164392944302387063456322036 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082E2LogArgument.num = (4209400710732417374430627319983791900017601 : Int) ∧ q11EdgeS000G039082E2LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (-3880535478460725158287979370935316666257599) (652190636193531164392944302387063456322036) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4209400710732417374430627319983791900017601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4209400710732417374430627319983791900017601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4209400710732417374430627319983791900017601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3130742741185218329706422813006355003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4209400710732417374430627319983791900017601 : Int) * 8 * (3130742741185218329706422813006355003125000 : Int) = (4209400710732417374430627319983791900017601 : Int) * 25045941929481746637651382504050840025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G039082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4209400710732417374430627319983791900017601) (3130742741185218329706422813006355003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3130742741185218329706422813006355003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130742741185218329706422813006355003124999 rfl
  have hInt42 : (4 : Int) * 3130742741185218329706422813006355003125000 < (4209400710732417374430627319983791900017601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105231167456378804466190707925955687552802 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G039082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4209400710732417374430627319983791900017601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G039082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G039082E2LogDown_exact : rdn (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK) = q11EdgeS000G039082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G039082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G039082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G039082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G039082E2LogArgument = N3.frac (4209400710732417374430627319983791900017601) (25045941929481746637651382504050840025000000) := rfl
  have hInt11 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4209400710732417374430627319983791900017601 : Int) * 4 * (6261485482370436659412845626012710006250000 : Int) = (4209400710732417374430627319983791900017601 : Int) * 25045941929481746637651382504050840025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK) = N3.frac (4209400710732417374430627319983791900017601) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6261485482370436659412845626012710006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (739167253593 : Int) * 6261485482370436659412845626012710006250000 ≤ (4209400710732417374430627319983791900017601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2655055537284492459497791294233953604235376 rfl
  have hInt19 : (4209400710732417374430627319983791900017601 : Int) * 1099511627776 < ((739167253593 : Int)+1) * 6261485482370436659412845626012710006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3606429945085944199915054331778756402014623 rfl
  have hBridge20 : (rdn (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK)) = N3.frac (739167253593) 1099511627776 := root129_rdn_cert (739167253593 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G039082E2LogDown = N3.frac (739167253593) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (739167253593 : Int) * 1099511627776 = (739167253593 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK)) = q11EdgeS000G039082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G039082E2LogUp_exact : rup (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK) = q11EdgeS000G039082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G039082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G039082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G039082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G039082E2LogArgument = N3.frac (4209400710732417374430627319983791900017601) (25045941929481746637651382504050840025000000) := rfl
  have hInt18 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4209400710732417374430627319983791900017601 : Int) * 4 * (6261485482370436659412845626012710006250000 : Int) = (4209400710732417374430627319983791900017601 : Int) * 25045941929481746637651382504050840025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK) = N3.frac (4209400710732417374430627319983791900017601) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6261485482370436659412845626012710006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((739167253594 : Int)-1) * 6261485482370436659412845626012710006250000 < (4209400710732417374430627319983791900017601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2655055537284492459497791294233953604235375 rfl
  have hInt26 : (4209400710732417374430627319983791900017601 : Int) * 1099511627776 ≤ (739167253594 : Int) * 6261485482370436659412845626012710006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3606429945085944199915054331778756402014624 rfl
  have hBridge27 : (rup (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK)) = N3.frac (739167253594) 1099511627776 := root129_rup_cert (739167253594 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G039082E2LogUp = N3.frac (369583626797) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (739167253594 : Int) * 549755813888 = (369583626797 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G039082E2LogArgument / pow2z q11EdgeS000G039082E2LogK)) = q11EdgeS000G039082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G039082E2LogY_exact : logCoordinate q11EdgeS000G039082E2LogDown = q11EdgeS000G039082E2LogY := by
  have hBridge1 : q11EdgeS000G039082E2LogDown = N3.frac (739167253593) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((739167253593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-360344374183 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082E2LogDown - (1 : Rat)) = N3.frac (-360344374183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((739167253593 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1838678881369 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082E2LogDown + (1 : Rat)) = N3.frac (1838678881369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-360344374183 : Int) * 1099511627776 * (1838678881369 : Int) = (-360344374183 : Int) * 1099511627776 * (1838678881369 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082E2LogDown - (1 : Rat)) / (q11EdgeS000G039082E2LogDown + (1 : Rat))) = N3.frac (-360344374183) (1838678881369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082E2LogDown = ((q11EdgeS000G039082E2LogDown - (1 : Rat)) / (q11EdgeS000G039082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082E2LogDown = N3.frac (-360344374183) (1838678881369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt23 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-360344374183 : Int) * 1838678881369 = (-360344374183 : Int) * 1838678881369 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082E2LogDown = q11EdgeS000G039082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082E2LogH0 : Rat := ((1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828 : Rat) / 1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465)
def q11EdgeS000G039082E2LogH1 : Rat := ((154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467 : Rat) / 452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065)
def q11EdgeS000G039082E2LogH2 : Rat := ((27534667170339449353608633538415845281657984221892644588752065656678663955808 : Rat) / 133887048054285793499561436417005377568174175562123153224468572627208127048665)
def q11EdgeS000G039082E2LogH3 : Rat := ((1166374781103651993213203124669831372716428962513935 : Rat) / 7920576377599310979760916345197382484516269663807253)
def q11EdgeS000G039082E2LogH4 : Rat := ((38356772928763970180713172 : Rat) / 334693262850443360356101939)
def q11EdgeS000G039082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082E2LogP1 : Rat := ((129848068005337916917489 : Rat) / 3380740028792357175314161)
def q11EdgeS000G039082E2LogP2 : Rat := ((16860520764718860397789417479522015267634065121 : Rat) / 11429403142278948022743025029144852070009047133921)
def q11EdgeS000G039082E2LogP3 : Rat := ((2189306046862626644842334706881632249670821378466558652240738609801169 : Rat) / 38639840708307588311561742111689863656038723105951847972429602489814755281)
def q11EdgeS000G039082E2LogP4 : Rat := ((284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641 : Rat) / 130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241)
def q11EdgeS000G039082E2LogP5 : Rat := ((36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449 : Rat) / 441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801)
def q11EdgeS000G039082E2LogP6 : Rat := ((4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561 : Rat) / 1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961)
theorem q11EdgeS000G039082E2LogH6_exact : hsum (q11EdgeS000G039082E2LogY ^ 2) 6 0 = q11EdgeS000G039082E2LogH6 := by
  have hBridge1 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt2 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge6 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge8 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082E2LogH5_exact : hsum (q11EdgeS000G039082E2LogY ^ 2) 5 1 = q11EdgeS000G039082E2LogH5 := by
  have hBridge1 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt2 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge6 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge8 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129848068005337916917489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3380740028792357175314161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH6)) = q11EdgeS000G039082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 5 0 q11EdgeS000G039082E2LogH6 q11EdgeS000G039082E2LogH5 q11EdgeS000G039082E2LogH6_exact hBridge32
theorem q11EdgeS000G039082E2LogH4_exact : hsum (q11EdgeS000G039082E2LogY ^ 2) 4 2 = q11EdgeS000G039082E2LogH4 := by
  have hBridge1 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt2 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge6 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge8 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E2LogH4 = N3.frac (38356772928763970180713172) (334693262850443360356101939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37188140316715928928455771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129848068005337916917489 : Int) * (1 : Int) * (37188140316715928928455771 : Int) = (129848068005337916917489 : Int) * 3380740028792357175314161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH5) = N3.frac (129848068005337916917489) (37188140316715928928455771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37188140316715928928455771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334693262850443360356101939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37188140316715928928455771 + (129848068005337916917489 : Int) * 9) * (334693262850443360356101939 : Int) = (38356772928763970180713172 : Int) * 9 * 37188140316715928928455771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH5)) = N3.frac (38356772928763970180713172) (334693262850443360356101939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334693262850443360356101939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334693262850443360356101939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38356772928763970180713172 : Int) * 334693262850443360356101939 = (38356772928763970180713172 : Int) * 334693262850443360356101939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH5)) = q11EdgeS000G039082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 4 1 q11EdgeS000G039082E2LogH5 q11EdgeS000G039082E2LogH4 q11EdgeS000G039082E2LogH5_exact hBridge32
theorem q11EdgeS000G039082E2LogH3_exact : hsum (q11EdgeS000G039082E2LogY ^ 2) 3 3 = q11EdgeS000G039082E2LogH3 := by
  have hBridge1 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt2 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge6 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge8 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E2LogH3 = N3.frac (1166374781103651993213203124669831372716428962513935) (7920576377599310979760916345197382484516269663807253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E2LogH4 = N3.frac (38356772928763970180713172) (334693262850443360356101939) := rfl
  have hInt19 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334693262850443360356101939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1131510911085615854251559477885340354930895666258179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129848068005337916917489 : Int) * (38356772928763970180713172 : Int) * (1131510911085615854251559477885340354930895666258179 : Int) = (4980552859719448423091949540641573969361899465108 : Int) * 3380740028792357175314161 * 334693262850443360356101939 := rfl
  have hBridge23 : ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH4) = N3.frac (4980552859719448423091949540641573969361899465108) (1131510911085615854251559477885340354930895666258179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1131510911085615854251559477885340354930895666258179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7920576377599310979760916345197382484516269663807253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1131510911085615854251559477885340354930895666258179 + (4980552859719448423091949540641573969361899465108 : Int) * 7) * (7920576377599310979760916345197382484516269663807253 : Int) = (1166374781103651993213203124669831372716428962513935 : Int) * 7 * 1131510911085615854251559477885340354930895666258179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH4)) = N3.frac (1166374781103651993213203124669831372716428962513935) (7920576377599310979760916345197382484516269663807253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7920576377599310979760916345197382484516269663807253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7920576377599310979760916345197382484516269663807253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1166374781103651993213203124669831372716428962513935 : Int) * 7920576377599310979760916345197382484516269663807253 = (1166374781103651993213203124669831372716428962513935 : Int) * 7920576377599310979760916345197382484516269663807253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH4)) = q11EdgeS000G039082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 3 2 q11EdgeS000G039082E2LogH4 q11EdgeS000G039082E2LogH3 q11EdgeS000G039082E2LogH4_exact hBridge32
theorem q11EdgeS000G039082E2LogH2_exact : hsum (q11EdgeS000G039082E2LogY ^ 2) 2 4 = q11EdgeS000G039082E2LogH2 := by
  have hBridge1 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt2 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge6 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge8 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E2LogH2 = N3.frac (27534667170339449353608633538415845281657984221892644588752065656678663955808) (133887048054285793499561436417005377568174175562123153224468572627208127048665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E2LogH3 = N3.frac (1166374781103651993213203124669831372716428962513935) (7920576377599310979760916345197382484516269663807253) := rfl
  have hInt19 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7920576377599310979760916345197382484516269663807253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26777409610857158699912287283401075513634835112424630644893714525441625409733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129848068005337916917489 : Int) * (1166374781103651993213203124669831372716428962513935 : Int) * (26777409610857158699912287283401075513634835112424630644893714525441625409733 : Int) = (151451511896458130739269251002953953604629821893602788771670226247407709215 : Int) * 3380740028792357175314161 * 7920576377599310979760916345197382484516269663807253 := rfl
  have hBridge23 : ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH3) = N3.frac (151451511896458130739269251002953953604629821893602788771670226247407709215) (26777409610857158699912287283401075513634835112424630644893714525441625409733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26777409610857158699912287283401075513634835112424630644893714525441625409733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133887048054285793499561436417005377568174175562123153224468572627208127048665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26777409610857158699912287283401075513634835112424630644893714525441625409733 + (151451511896458130739269251002953953604629821893602788771670226247407709215 : Int) * 5) * (133887048054285793499561436417005377568174175562123153224468572627208127048665 : Int) = (27534667170339449353608633538415845281657984221892644588752065656678663955808 : Int) * 5 * 26777409610857158699912287283401075513634835112424630644893714525441625409733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH3)) = N3.frac (27534667170339449353608633538415845281657984221892644588752065656678663955808) (133887048054285793499561436417005377568174175562123153224468572627208127048665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133887048054285793499561436417005377568174175562123153224468572627208127048665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133887048054285793499561436417005377568174175562123153224468572627208127048665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27534667170339449353608633538415845281657984221892644588752065656678663955808 : Int) * 133887048054285793499561436417005377568174175562123153224468572627208127048665 = (27534667170339449353608633538415845281657984221892644588752065656678663955808 : Int) * 133887048054285793499561436417005377568174175562123153224468572627208127048665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH3)) = q11EdgeS000G039082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 2 3 q11EdgeS000G039082E2LogH3 q11EdgeS000G039082E2LogH2 q11EdgeS000G039082E2LogH3_exact hBridge32
theorem q11EdgeS000G039082E2LogH1_exact : hsum (q11EdgeS000G039082E2LogY ^ 2) 1 5 = q11EdgeS000G039082E2LogH1 := by
  have hBridge1 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt2 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge6 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge8 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E2LogH1 = N3.frac (154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467) (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E2LogH2 = N3.frac (27534667170339449353608633538415845281657984221892644588752065656678663955808) (133887048054285793499561436417005377568174175562123153224468572627208127048665) := rfl
  have hInt19 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133887048054285793499561436417005377568174175562123153224468572627208127048665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129848068005337916917489 : Int) * (27534667170339449353608633538415845281657984221892644588752065656678663955808 : Int) * (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) = (3575323335238582168455913812666689521106083219697345335389000840121549473874285693412781530278326112 : Int) * 3380740028792357175314161 * 133887048054285793499561436417005377568174175562123153224468572627208127048665 := rfl
  have hBridge23 : ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH2) = N3.frac (3575323335238582168455913812666689521106083219697345335389000840121549473874285693412781530278326112) (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 + (3575323335238582168455913812666689521106083219697345335389000840121549473874285693412781530278326112 : Int) * 3) * (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) = (154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467 : Int) * 3 * 452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH2)) = N3.frac (154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467) (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467 : Int) * 452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 = (154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467 : Int) * 452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH2)) = q11EdgeS000G039082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 1 4 q11EdgeS000G039082E2LogH2 q11EdgeS000G039082E2LogH1 q11EdgeS000G039082E2LogH2_exact hBridge32
theorem q11EdgeS000G039082E2LogH0_exact : hsum (q11EdgeS000G039082E2LogY ^ 2) 0 6 = q11EdgeS000G039082E2LogH0 := by
  have hBridge1 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt2 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge6 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge8 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E2LogH0 = N3.frac (1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828) (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E2LogH1 = N3.frac (154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467) (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065) := rfl
  have hInt19 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129848068005337916917489 : Int) * (154454424233228536249507505620625130356411402404596955618752760296332172148427785824438654637981874467 : Int) * (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) = (20055608581561571718562089126960756730424988653100773358828268237885726512640564761368501834346890892447434216574742794853363 : Int) * 3380740028792357175314161 * 452637302693969862243154775423875322505915957554698830850091278368631868023660500393077619323110645065 := rfl
  have hBridge23 : ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH1) = N3.frac (20055608581561571718562089126960756730424988653100773358828268237885726512640564761368501834346890892447434216574742794853363) (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 + (20055608581561571718562089126960756730424988653100773358828268237885726512640564761368501834346890892447434216574742794853363 : Int) * 1) * (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) = (1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828 : Int) * 1 * 1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH1)) = N3.frac (1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828) (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828 : Int) * 1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 = (1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828 : Int) * 1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082E2LogY ^ 2) * q11EdgeS000G039082E2LogH1)) = q11EdgeS000G039082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 0 5 q11EdgeS000G039082E2LogH1 q11EdgeS000G039082E2LogH0 q11EdgeS000G039082E2LogH1_exact hBridge32
theorem q11EdgeS000G039082E2LogP0_exact : (q11EdgeS000G039082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082E2LogP0 := by
  have hBridge1 : q11EdgeS000G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082E2LogP1_exact : (q11EdgeS000G039082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082E2LogP1 := by
  have hBridge1 : q11EdgeS000G039082E2LogP1 = N3.frac (129848068005337916917489) (3380740028792357175314161) := rfl
  have hBridge2 : q11EdgeS000G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt4 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge8 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge10 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129848068005337916917489 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1 * 3380740028792357175314161 := rfl
  have hBridge15 : (q11EdgeS000G039082E2LogP0 * (q11EdgeS000G039082E2LogY ^ 2)) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129848068005337916917489 : Int) * 3380740028792357175314161 = (129848068005337916917489 : Int) * 3380740028792357175314161 := rfl
  have hBridge19 : (q11EdgeS000G039082E2LogP0 * (q11EdgeS000G039082E2LogY ^ 2)) = q11EdgeS000G039082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 0 q11EdgeS000G039082E2LogP0 q11EdgeS000G039082E2LogP1 q11EdgeS000G039082E2LogP0_exact hBridge19
theorem q11EdgeS000G039082E2LogP2_exact : (q11EdgeS000G039082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082E2LogP2 := by
  have hBridge1 : q11EdgeS000G039082E2LogP2 = N3.frac (16860520764718860397789417479522015267634065121) (11429403142278948022743025029144852070009047133921) := rfl
  have hBridge2 : q11EdgeS000G039082E2LogP1 = N3.frac (129848068005337916917489) (3380740028792357175314161) := rfl
  have hBridge3 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt4 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge8 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge10 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge9.trans hBridge8
  have hInt11 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11429403142278948022743025029144852070009047133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129848068005337916917489 : Int) * (129848068005337916917489 : Int) * (11429403142278948022743025029144852070009047133921 : Int) = (16860520764718860397789417479522015267634065121 : Int) * 3380740028792357175314161 * 3380740028792357175314161 := rfl
  have hBridge15 : (q11EdgeS000G039082E2LogP1 * (q11EdgeS000G039082E2LogY ^ 2)) = N3.frac (16860520764718860397789417479522015267634065121) (11429403142278948022743025029144852070009047133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11429403142278948022743025029144852070009047133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11429403142278948022743025029144852070009047133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16860520764718860397789417479522015267634065121 : Int) * 11429403142278948022743025029144852070009047133921 = (16860520764718860397789417479522015267634065121 : Int) * 11429403142278948022743025029144852070009047133921 := rfl
  have hBridge19 : (q11EdgeS000G039082E2LogP1 * (q11EdgeS000G039082E2LogY ^ 2)) = q11EdgeS000G039082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 1 q11EdgeS000G039082E2LogP1 q11EdgeS000G039082E2LogP2 q11EdgeS000G039082E2LogP1_exact hBridge19
theorem q11EdgeS000G039082E2LogP3_exact : (q11EdgeS000G039082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082E2LogP3 := by
  have hBridge1 : q11EdgeS000G039082E2LogP3 = N3.frac (2189306046862626644842334706881632249670821378466558652240738609801169) (38639840708307588311561742111689863656038723105951847972429602489814755281) := rfl
  have hBridge2 : q11EdgeS000G039082E2LogP2 = N3.frac (16860520764718860397789417479522015267634065121) (11429403142278948022743025029144852070009047133921) := rfl
  have hBridge3 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt4 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge8 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge10 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge9.trans hBridge8
  have hInt11 : (11429403142278948022743025029144852070009047133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38639840708307588311561742111689863656038723105951847972429602489814755281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16860520764718860397789417479522015267634065121 : Int) * (129848068005337916917489 : Int) * (38639840708307588311561742111689863656038723105951847972429602489814755281 : Int) = (2189306046862626644842334706881632249670821378466558652240738609801169 : Int) * 11429403142278948022743025029144852070009047133921 * 3380740028792357175314161 := rfl
  have hBridge15 : (q11EdgeS000G039082E2LogP2 * (q11EdgeS000G039082E2LogY ^ 2)) = N3.frac (2189306046862626644842334706881632249670821378466558652240738609801169) (38639840708307588311561742111689863656038723105951847972429602489814755281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38639840708307588311561742111689863656038723105951847972429602489814755281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38639840708307588311561742111689863656038723105951847972429602489814755281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2189306046862626644842334706881632249670821378466558652240738609801169 : Int) * 38639840708307588311561742111689863656038723105951847972429602489814755281 = (2189306046862626644842334706881632249670821378466558652240738609801169 : Int) * 38639840708307588311561742111689863656038723105951847972429602489814755281 := rfl
  have hBridge19 : (q11EdgeS000G039082E2LogP2 * (q11EdgeS000G039082E2LogY ^ 2)) = q11EdgeS000G039082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 2 q11EdgeS000G039082E2LogP2 q11EdgeS000G039082E2LogP3 q11EdgeS000G039082E2LogP2_exact hBridge19
theorem q11EdgeS000G039082E2LogP4_exact : (q11EdgeS000G039082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082E2LogP4 := by
  have hBridge1 : q11EdgeS000G039082E2LogP4 = N3.frac (284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641) (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241) := rfl
  have hBridge2 : q11EdgeS000G039082E2LogP3 = N3.frac (2189306046862626644842334706881632249670821378466558652240738609801169) (38639840708307588311561742111689863656038723105951847972429602489814755281) := rfl
  have hBridge3 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt4 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge8 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge10 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge9.trans hBridge8
  have hInt11 : (38639840708307588311561742111689863656038723105951847972429602489814755281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2189306046862626644842334706881632249670821378466558652240738609801169 : Int) * (129848068005337916917489 : Int) * (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 : Int) = (284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641 : Int) * 38639840708307588311561742111689863656038723105951847972429602489814755281 * 3380740028792357175314161 := rfl
  have hBridge15 : (q11EdgeS000G039082E2LogP3 * (q11EdgeS000G039082E2LogY ^ 2)) = N3.frac (284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641) (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641 : Int) * 130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 = (284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641 : Int) * 130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 := rfl
  have hBridge19 : (q11EdgeS000G039082E2LogP3 * (q11EdgeS000G039082E2LogY ^ 2)) = q11EdgeS000G039082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 3 q11EdgeS000G039082E2LogP3 q11EdgeS000G039082E2LogP4 q11EdgeS000G039082E2LogP3_exact hBridge19
theorem q11EdgeS000G039082E2LogP5_exact : (q11EdgeS000G039082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082E2LogP5 := by
  have hBridge1 : q11EdgeS000G039082E2LogP5 = N3.frac (36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449) (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801) := rfl
  have hBridge2 : q11EdgeS000G039082E2LogP4 = N3.frac (284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641) (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241) := rfl
  have hBridge3 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt4 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge8 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge10 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge9.trans hBridge8
  have hInt11 : (130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (284277160457515865023208306497400925965217394740735206889634713978326364554270443191668744641 : Int) * (129848068005337916917489 : Int) * (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 : Int) = (36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449 : Int) * 130631256188735890979265447452777870853078198428484511067847410784597941709570129983572184508834241 * 3380740028792357175314161 := rfl
  have hBridge15 : (q11EdgeS000G039082E2LogP4 * (q11EdgeS000G039082E2LogY ^ 2)) = N3.frac (36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449) (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449 : Int) * 441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 = (36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449 : Int) * 441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 := rfl
  have hBridge19 : (q11EdgeS000G039082E2LogP4 * (q11EdgeS000G039082E2LogY ^ 2)) = q11EdgeS000G039082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 4 q11EdgeS000G039082E2LogP4 q11EdgeS000G039082E2LogP5 q11EdgeS000G039082E2LogP4_exact hBridge19
theorem q11EdgeS000G039082E2LogP6_exact : (q11EdgeS000G039082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082E2LogP6 := by
  have hBridge1 : q11EdgeS000G039082E2LogP6 = N3.frac (4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561) (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961) := rfl
  have hBridge2 : q11EdgeS000G039082E2LogP5 = N3.frac (36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449) (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801) := rfl
  have hBridge3 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hInt4 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge8 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge10 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge9.trans hBridge8
  have hInt11 : (441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36912840063451879016674282687406354732858260188196255051965585431720167918700094245778691143192137900200073007926449 : Int) * (129848068005337916917489 : Int) * (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 : Int) = (4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561 : Int) * 441630316808688762515294099713884997550347004330176311991038092053116077645889058131935199220003752297466430799509048986801 * 3380740028792357175314161 := rfl
  have hBridge15 : (q11EdgeS000G039082E2LogP5 * (q11EdgeS000G039082E2LogY ^ 2)) = N3.frac (4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561) (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561 : Int) * 1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 = (4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561 : Int) * 1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 := rfl
  have hBridge19 : (q11EdgeS000G039082E2LogP5 * (q11EdgeS000G039082E2LogY ^ 2)) = q11EdgeS000G039082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2LogY ^ 2) 5 q11EdgeS000G039082E2LogP5 q11EdgeS000G039082E2LogP6 q11EdgeS000G039082E2LogP5_exact hBridge19
def q11EdgeS000G039082E2LogPositive : QI := ⟨((-1960859722163 : Rat) / 1099511627776), ((-1960859719283 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082E2LogPositive_exact : logPos q11EdgeS000G039082E2LogArgument q11EdgeS000G039082E2LogK = q11EdgeS000G039082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082E2LogArgument q11EdgeS000G039082E2LogK q11EdgeS000G039082E2LogDown q11EdgeS000G039082E2LogUp q11EdgeS000G039082E2LogY q11EdgeS000G039082E2LogH0 q11EdgeS000G039082E2LogP6 q11EdgeS000G039082E2LogPositive
    q11EdgeS000G039082E2LogDown_exact q11EdgeS000G039082E2LogUp_exact q11EdgeS000G039082E2LogY_exact q11EdgeS000G039082E2LogH0_exact q11EdgeS000G039082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E2LogDown = N3.frac (739167253593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082E2LogUp = N3.frac (369583626797) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G039082E2LogY = N3.frac (-360344374183) (1838678881369) := rfl
  have hBridge7 : q11EdgeS000G039082E2LogH0 = N3.frac (1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828) (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465) := rfl
  have hBridge8 : q11EdgeS000G039082E2LogP6 = N3.frac (4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561) (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (739167253593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739167253592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1838678881369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1838678881368 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-360344374183 : Int) * 1 < (0 : Int) * 1838678881369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360344374182 rfl
  have hBridge16 : q11EdgeS000G039082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082E2LogY) = N3.frac (360344374183) (1838678881369) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-360344374183) (1838678881369))
  have hInt18 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-360344374183 : Int) * (1550304656323668133834056144635572273242377358657161694407775257201932935555646151188523967131659892603168616936873597534118828 : Int) * (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 : Int) = (-558643561175943087177412449811191023401591145580443468022409665865742387320735381722221270587554445566089786032943370920007861066017417524 : Int) * 1838678881369 * 1530249047742106562115494055508611516511952370004060921048946988964047209043005586427155465297313001710721182720298854739265465 := rfl
  have hBridge22 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0) = N3.frac (-558643561175943087177412449811191023401591145580443468022409665865742387320735381722221270587554445566089786032943370920007861066017417524) (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-558643561175943087177412449811191023401591145580443468022409665865742387320735381722221270587554445566089786032943370920007861066017417524 : Int) * (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 : Int) = (-1117287122351886174354824899622382046803182291160886936044819331731484774641470763444442541175108891132179572065886741840015722132034835048 : Int) * 1 * 2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) = N3.frac (-1117287122351886174354824899622382046803182291160886936044819331731484774641470763444442541175108891132179572065886741840015722132034835048) (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2745216134152078676835270963395058846704440386341213052186409127553555577124213937097143526241480442690259360350933738673014951694543821291377466223056749167609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (360344374183 : Int) * (4793060966829261574732160909455134040459401531294568953619098953587771502176987313251701276348491236508105455786093871577375502909713766561 : Int) * (2745216134152078676835270963395058846704440386341213052186409127553555577124213937097143526241480442690259360350933738673014951694543821291377466223056749167609 : Int) = (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663 : Int) * 1838678881369 * 1493037289963384267988871390374753156071169597423005083581704690125228314115826671741928537639362167831052996372168144249047317178950814985917388961 := rfl
  have hBridge32 : ((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) = N3.frac (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663) (2745216134152078676835270963395058846704440386341213052186409127553555577124213937097143526241480442690259360350933738673014951694543821291377466223056749167609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1838678881369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-360344374183 : Int) * (-360344374183 : Int) * (3380740028792357175314161 : Int) = (129848068005337916917489 : Int) * 1838678881369 * 1838678881369 := rfl
  have hBridge37 : (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) = N3.frac (129848068005337916917489) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082E2LogY ^ 2) = (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogY) := pow_two q11EdgeS000G039082E2LogY
  have hBridge39 : (q11EdgeS000G039082E2LogY ^ 2) = N3.frac (129848068005337916917489) (3380740028792357175314161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3380740028792357175314161 - (129848068005337916917489 : Int) * 1) * (3380740028792357175314161 : Int) = (3250891960787019258396672 : Int) * 1 * 3380740028792357175314161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2)) = N3.frac (3250891960787019258396672) (3380740028792357175314161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2745216134152078676835270963395058846704440386341213052186409127553555577124213937097143526241480442690259360350933738673014951694543821291377466223056749167609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3380740028792357175314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2639777381618343533953876000417365133245488591043605308501325295281447552383476996485540786102655335591158708266688843835325422773727324688996409491032132026368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3250891960787019258396672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663 : Int) * 3380740028792357175314161 * (2639777381618343533953876000417365133245488591043605308501325295281447552383476996485540786102655335591158708266688843835325422773727324688996409491032132026368 : Int) = (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663 : Int) * 2745216134152078676835270963395058846704440386341213052186409127553555577124213937097143526241480442690259360350933738673014951694543821291377466223056749167609 * (3250891960787019258396672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))) = N3.frac (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663) (2639777381618343533953876000417365133245488591043605308501325295281447552383476996485540786102655335591158708266688843835325422773727324688996409491032132026368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2639777381618343533953876000417365133245488591043605308501325295281447552383476996485540786102655335591158708266688843835325422773727324688996409491032132026368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663 : Int) * (1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 : Int) = (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663 : Int) * 1 * 2639777381618343533953876000417365133245488591043605308501325295281447552383476996485540786102655335591158708266688843835325422773727324688996409491032132026368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2)))) = N3.frac (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663) (1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G039082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G039082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G039082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G039082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((369583626797 : Int) * 1099511627776 - (739167253593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G039082E2LogUp - q11EdgeS000G039082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (739167253593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (739167253593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (739167253593 : Int) = (1 : Int) * 1099511627776 * (739167253593 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082E2LogUp - q11EdgeS000G039082E2LogDown) / q11EdgeS000G039082E2LogDown) = N3.frac (1) (739167253593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1117287122351886174354824899622382046803182291160886936044819331731484774641470763444442541175108891132179572065886741840015722132034835048 : Int) * 1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 - (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663 : Int) * 2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585) * (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) = (-605363289318962790045044011243989255748003648174523305997215021362786620462328842944807942498448957120071027772367156938323268739810669672409764111225854223029141 : Int) * 2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 * 1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) = N3.frac (-605363289318962790045044011243989255748003648174523305997215021362786620462328842944807942498448957120071027772367156938323268739810669672409764111225854223029141) (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-605363289318962790045044011243989255748003648174523305997215021362786620462328842944807942498448957120071027772367156938323268739810669672409764111225854223029141 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520) * (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 : Int) = (-259278244719191188874783779640599643736576357274276791462578663674847426553676679035236355815886617083412106670634499141057098721330464376580677374135272539414561835417099947397 : Int) * 1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) + ((q11EdgeS000G039082E2LogK : Rat) * L2.hi)) = N3.frac (-259278244719191188874783779640599643736576357274276791462578663674847426553676679035236355815886617083412106670634499141057098721330464376580677374135272539414561835417099947397) (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1117287122351886174354824899622382046803182291160886936044819331731484774641470763444442541175108891132179572065886741840015722132034835048 : Int) * 1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 + (1727152554513055183958869608760866403325723246613053339418615365386935684513568315498014879185859414035773102672207972467640946657595702763083297094663 : Int) * 2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585) * (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) = (-605363285329240389119886536299000459510402256492102606321061807305785126418507411718465133698034586200735781349731289765522852339560082893363690728503437934357611 : Int) * 2813636607318433968830110924165343015526587256397275124301605675763795110482100012665500060337518168986928407578411750641364449346933621585 * 1319888690809171766976938000208682566622744295521802654250662647640723776191738498242770393051327667795579354133344421917662711386863662344498204745516066013184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) = N3.frac (-605363285329240389119886536299000459510402256492102606321061807305785126418507411718465133698034586200735781349731289765522852339560082893363690728503437934357611) (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (739167253593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-605363285329240389119886536299000459510402256492102606321061807305785126418507411718465133698034586200735781349731289765522852339560082893363690728503437934357611 : Int) * 739167253593 + (1 : Int) * 1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520) * (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) = (-605363285327177971675831314000707414637981139163324586057003496744950612290687724495789451334676803408776627471100094636000908954023781268230954137554673828260971 : Int) * 1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 * 739167253593 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) + ((q11EdgeS000G039082E2LogUp - q11EdgeS000G039082E2LogDown) / q11EdgeS000G039082E2LogDown)) = N3.frac (-605363285327177971675831314000707414637981139163324586057003496744950612290687724495789451334676803408776627471100094636000908954023781268230954137554673828260971) (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-605363285327177971675831314000707414637981139163324586057003496744950612290687724495789451334676803408776627471100094636000908954023781268230954137554673828260971 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520) * (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 : Int) = (-259278244338504923084582436092869099847364775491775496690515402266948392787601530532403126456567400389320767567964246415939401187357255565888022684634956353007094865644556792443 : Int) * 1524471437884593390858363390241028364449269661327682065659515358025035961501457965470399803974283456303894154024012807314900431651827530007895426481071056245227520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) + ((q11EdgeS000G039082E2LogUp - q11EdgeS000G039082E2LogDown) / q11EdgeS000G039082E2LogDown)) + ((q11EdgeS000G039082E2LogK : Rat) * L2.lo)) = N3.frac (-259278244338504923084582436092869099847364775491775496690515402266948392787601530532403126456567400389320767567964246415939401187357255565888022684634956353007094865644556792443) (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1960859722163 : Int) * 145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 ≤ (-259278244719191188874783779640599643736576357274276791462578663674847426553676679035236355815886617083412106670634499141057098721330464376580677374135272539414561835417099947397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104054445440983881701719650605838007170805136366362286621673184191304646168115639846216677757013669007904147459696992095219127472840478394145977640563411638738228932240555900928 rfl
  have hInt115 : (-259278244719191188874783779640599643736576357274276791462578663674847426553676679035236355815886617083412106670634499141057098721330464376580677374135272539414561835417099947397 : Int) * 1099511627776 < ((-1960859722163 : Int)+1) * 145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41330480199560379358838991804538385618012237036012177953094439521715293397681971912053567220392208706624332500173614071134139400693488624734430310893712713261771067759444099071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) + ((q11EdgeS000G039082E2LogK : Rat) * L2.hi))) = N3.frac (-1960859722163) 1099511627776 := root129_rdn_cert (-1960859722163 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1960859719283 : Int)-1) * 145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 < (-259278244338504923084582436092869099847364775491775496690515402266948392787601530532403126456567400389320767567964246415939401187357255565888022684634956353007094865644556792443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109829297265318443300793213393039259115333318589154216512152634801772773327884748514006930323133426880979104959681335928267678787175222736623991579057055766301341706919694303231 rfl
  have hInt119 : (-259278244338504923084582436092869099847364775491775496690515402266948392787601530532403126456567400389320767567964246415939401187357255565888022684634956353007094865644556792443 : Int) * 1099511627776 ≤ (-1960859719283 : Int) * 145384925640544261060558642410376392788817373402374464574767623713019939565797611758270244977405877714528479959870606166353266873533967018880407951457124352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35555628375225817759765429017337133673484054813220248062614988911247166237912863244263314654272450833549375000189270238085588086358744282256416372400068585698658293080305696768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) + ((q11EdgeS000G039082E2LogUp - q11EdgeS000G039082E2LogDown) / q11EdgeS000G039082E2LogDown)) + ((q11EdgeS000G039082E2LogK : Rat) * L2.lo))) = N3.frac (-1960859719283) 1099511627776 := root129_rup_cert (-1960859719283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082E2LogPositive.lo = N3.frac (-1960859722163) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G039082E2LogPositive.hi = N3.frac (-1960859719283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1960859722163 : Int) * 1099511627776 = (-1960859722163 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) + ((q11EdgeS000G039082E2LogK : Rat) * L2.hi))) = q11EdgeS000G039082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1960859719283 : Int) * 1099511627776 = (-1960859719283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082E2LogY * q11EdgeS000G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E2LogY) * q11EdgeS000G039082E2LogP6) / ((1 : Rat) - (q11EdgeS000G039082E2LogY ^ 2))))) + ((q11EdgeS000G039082E2LogUp - q11EdgeS000G039082E2LogDown) / q11EdgeS000G039082E2LogDown)) + ((q11EdgeS000G039082E2LogK : Rat) * L2.lo))) = q11EdgeS000G039082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082E2LogValue : QI := ⟨((-1960859722163 : Rat) / 1099511627776), ((-1960859719283 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082E2LogValue_exact : logI q11EdgeS000G039082E2LogArgument = q11EdgeS000G039082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082E2LogArgument q11EdgeS000G039082E2LogK q11EdgeS000G039082E2LogPositive q11EdgeS000G039082E2LogValue q11EdgeS000G039082E2LogK_exact q11EdgeS000G039082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E2LogArgument = N3.frac (4209400710732417374430627319983791900017601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (4209400710732417374430627319983791900017601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4209400710732417374430627319983791900017600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082E2LogPositive.lo = N3.frac (-1960859722163) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G039082E2LogPositive.hi = N3.frac (-1960859719283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G039082E2LogValue.lo = N3.frac (-1960859722163) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G039082E2LogValue.hi = N3.frac (-1960859719283) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1960859722163 : Int) * 1099511627776 = (-1960859722163 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G039082E2LogPositive.lo = q11EdgeS000G039082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1960859719283 : Int) * 1099511627776 = (-1960859719283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G039082E2LogPositive.hi = q11EdgeS000G039082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082E2AtanMagnitude : Rat := ((2022126100500647288801 : Rat) / 346996749850000000000)
def q11EdgeS000G039082E2AtanReduced : Rat := ((346996749850000000000 : Rat) / 2022126100500647288801)
def q11EdgeS000G039082E2AtanRatio : Rat := ((-634139101100647288801 : Rat) / 8435501151852589155204)
def q11EdgeS000G039082E2AtanDown : Rat := ((-1291497281 : Rat) / 17179869184)
def q11EdgeS000G039082E2AtanUp : Rat := ((-82655825983 : Rat) / 1099511627776)
def q11EdgeS000G039082E2AtanIndex : Nat := 1
theorem q11EdgeS000G039082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082E2AtanArgument = q11EdgeS000G039082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082E2AtanArgument = N3.frac (2022126100500647288801) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (2022126100500647288801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022126100500647288801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082E2AtanMagnitude = N3.frac (2022126100500647288801) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2022126100500647288801 : Int) * 346996749850000000000 = (2022126100500647288801 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082E2AtanArgument = q11EdgeS000G039082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082E2AtanMagnitude = q11EdgeS000G039082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G039082E2AtanMagnitude = N3.frac (2022126100500647288801) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (2022126100500647288801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1675129350650647288800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (2022126100500647288801 : Int) = (346996749850000000000 : Int) * 1 * (2022126100500647288801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082E2AtanMagnitude) = N3.frac (346996749850000000000) (2022126100500647288801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082E2AtanReduced = N3.frac (346996749850000000000) (2022126100500647288801) := rfl
  have hInt14 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 2022126100500647288801 = (346996749850000000000 : Int) * 2022126100500647288801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082E2AtanMagnitude) = q11EdgeS000G039082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082E2AtanIndex_exact : atIdx q11EdgeS000G039082E2AtanReduced = q11EdgeS000G039082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G039082E2AtanReduced = N3.frac (346996749850000000000) (2022126100500647288801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2022126100500647288801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022126100500647288800 rfl
  have hInt12 : (1 : Int) * 2022126100500647288801 ≤ (346996749850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753847898299352711199 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G039082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2022126100500647288801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022126100500647288800 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (346996749850000000000 : Int) * 8 < (3 : Int) * 2022126100500647288801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3290404302701941866402 rfl
  have hBridge25 : q11EdgeS000G039082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G039082E2AtanIndex]
theorem q11EdgeS000G039082E2AtanRatio_exact : (q11EdgeS000G039082E2AtanReduced - (q11EdgeS000G039082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082E2AtanReduced * ((q11EdgeS000G039082E2AtanIndex : Rat) / 4)) = q11EdgeS000G039082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G039082E2AtanReduced = N3.frac (346996749850000000000) (2022126100500647288801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G039082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G039082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G039082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8088504402002589155204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 4 - (1 : Int) * 2022126100500647288801) * (8088504402002589155204 : Int) = (-634139101100647288801 : Int) * 2022126100500647288801 * 4 := rfl
  have hBridge16 : (q11EdgeS000G039082E2AtanReduced - ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-634139101100647288801) (8088504402002589155204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (1 : Int) * (2022126100500647288801 : Int) = (86749187462500000000 : Int) * 2022126100500647288801 * 4 := rfl
  have hBridge22 : (q11EdgeS000G039082E2AtanReduced * ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (86749187462500000000) (2022126100500647288801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2022126100500647288801 + (86749187462500000000 : Int) * 1) * (2022126100500647288801 : Int) = (2108875287963147288801 : Int) * 1 * 2022126100500647288801 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082E2AtanReduced * ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2108875287963147288801) (2022126100500647288801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8088504402002589155204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2022126100500647288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8435501151852589155204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2108875287963147288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-634139101100647288801 : Int) * 2022126100500647288801 * (8435501151852589155204 : Int) = (-634139101100647288801 : Int) * 8088504402002589155204 * (2108875287963147288801 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082E2AtanReduced - ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082E2AtanReduced * ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-634139101100647288801) (8435501151852589155204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082E2AtanRatio = N3.frac (-634139101100647288801) (8435501151852589155204) := rfl
  have hInt35 : (8435501151852589155204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8435501151852589155204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-634139101100647288801 : Int) * 8435501151852589155204 = (-634139101100647288801 : Int) * 8435501151852589155204 := rfl
  have hBridge38 : ((q11EdgeS000G039082E2AtanReduced - ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082E2AtanReduced * ((q11EdgeS000G039082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082E2AtanDown_exact : rdn q11EdgeS000G039082E2AtanRatio = q11EdgeS000G039082E2AtanDown := by
  have hBridge1 : q11EdgeS000G039082E2AtanRatio = N3.frac (-634139101100647288801) (8435501151852589155204) := rfl
  have hInt2 : 0 < (8435501151852589155204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82655825984 : Int) * 8435501151852589155204 ≤ (-634139101100647288801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7777034715558706684160 rfl
  have hInt4 : (-634139101100647288801 : Int) * 1099511627776 < ((-82655825984 : Int)+1) * 8435501151852589155204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658466436293882471043 rfl
  have hBridge5 : (rdn q11EdgeS000G039082E2AtanRatio) = N3.frac (-82655825984) 1099511627776 := root129_rdn_cert (-82655825984 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82655825984 : Int) * 17179869184 = (-1291497281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082E2AtanRatio) = q11EdgeS000G039082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082E2AtanUp_exact : rup q11EdgeS000G039082E2AtanRatio = q11EdgeS000G039082E2AtanUp := by
  have hBridge1 : q11EdgeS000G039082E2AtanRatio = N3.frac (-634139101100647288801) (8435501151852589155204) := rfl
  have hInt2 : 0 < (8435501151852589155204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82655825983 : Int)-1) * 8435501151852589155204 < (-634139101100647288801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7777034715558706684159 rfl
  have hInt4 : (-634139101100647288801 : Int) * 1099511627776 ≤ (-82655825983 : Int) * 8435501151852589155204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658466436293882471044 rfl
  have hBridge5 : (rup q11EdgeS000G039082E2AtanRatio) = N3.frac (-82655825983) 1099511627776 := root129_rup_cert (-82655825983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082E2AtanUp = N3.frac (-82655825983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82655825983 : Int) * 1099511627776 = (-82655825983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082E2AtanRatio) = q11EdgeS000G039082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082E2AtanH0 : Rat := ((7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS000G039082E2AtanH1 : Rat := ((8735175754893998305780671697772739513834520543965819934318467191033224604498688630587 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS000G039082E2AtanH2 : Rat := ((17746120078774665478708894519263866755599701608202635143070111813 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS000G039082E2AtanH3 : Rat := ((8586384753967086505641722930634923634664255 : Rat) / (693 * 2 ^ 136))
def q11EdgeS000G039082E2AtanH4 : Rat := ((3231615269931407547767 : Rat) / (99 * 2 ^ 68))
def q11EdgeS000G039082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082E2AtanP1 : Rat := ((1667965226830392961 : Rat) / (1 * 2 ^ 68))
def q11EdgeS000G039082E2AtanP2 : Rat := ((2782107997915364242415900841678347521 : Rat) / (1 * 2 ^ 136))
def q11EdgeS000G039082E2AtanP3 : Rat := ((4640459397809550945684277974036876835574979953550199681 : Rat) / (1 * 2 ^ 204))
def q11EdgeS000G039082E2AtanP4 : Rat := ((7740124912064636367824140359478359161391549556854246054408485681246845441 : Rat) / (1 * 2 ^ 272))
def q11EdgeS000G039082E2AtanP5 : Rat := ((12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801 : Rat) / (1 * 2 ^ 340))
def q11EdgeS000G039082E2AtanP6 : Rat := ((21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS000G039082E2AtanH6_exact : hsum (-q11EdgeS000G039082E2AtanDown ^ 2) 6 0 = q11EdgeS000G039082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge8 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (-1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082E2AtanH5_exact : hsum (-q11EdgeS000G039082E2AtanDown ^ 2) 5 1 = q11EdgeS000G039082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge8 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (-1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1667965226830392961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH6)) = q11EdgeS000G039082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E2AtanDown ^ 2) 5 0 q11EdgeS000G039082E2AtanH6 q11EdgeS000G039082E2AtanH5 q11EdgeS000G039082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee693f8e3e4e2c86 : q11EdgeS000G039082E2AtanH4 = N3.frac (3231615269931407547767) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanH4_exact : hsum (-q11EdgeS000G039082E2AtanDown ^ 2) 4 2 = q11EdgeS000G039082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge8 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (-1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E2AtanH4 = N3.frac (3231615269931407547767) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_ee693f8e3e4e2c86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1667965226830392961 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1667965226830392961 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH5) = N3.frac (-1667965226830392961) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1667965226830392961 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3231615269931407547767 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH5)) = N3.frac (3231615269931407547767) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3231615269931407547767 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3231615269931407547767 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH5)) = q11EdgeS000G039082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E2AtanDown ^ 2) 4 1 q11EdgeS000G039082E2AtanH5 q11EdgeS000G039082E2AtanH4 q11EdgeS000G039082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9eddb25a9a0181e3 : q11EdgeS000G039082E2AtanH3 = N3.frac (8586384753967086505641722930634923634664255) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanH3_exact : hsum (-q11EdgeS000G039082E2AtanDown ^ 2) 3 3 = q11EdgeS000G039082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge8 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (-1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E2AtanH3 = N3.frac (8586384753967086505641722930634923634664255) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9eddb25a9a0181e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E2AtanH4 = N3.frac (3231615269931407547767) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_ee693f8e3e4e2c86
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1667965226830392961 : Int) * (3231615269931407547767 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-5390221896739701767720445730829988068087 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH4) = N3.frac (-5390221896739701767720445730829988068087) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-5390221896739701767720445730829988068087 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8586384753967086505641722930634923634664255 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH4)) = N3.frac (8586384753967086505641722930634923634664255) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8586384753967086505641722930634923634664255 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8586384753967086505641722930634923634664255 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH4)) = q11EdgeS000G039082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E2AtanDown ^ 2) 3 2 q11EdgeS000G039082E2AtanH4 q11EdgeS000G039082E2AtanH3 q11EdgeS000G039082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1fc8db1a6957c90b : q11EdgeS000G039082E2AtanH2 = N3.frac (17746120078774665478708894519263866755599701608202635143070111813) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanH2_exact : hsum (-q11EdgeS000G039082E2AtanDown ^ 2) 2 4 = q11EdgeS000G039082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge8 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (-1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E2AtanH2 = N3.frac (17746120078774665478708894519263866755599701608202635143070111813) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_1fc8db1a6957c90b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E2AtanH3 = N3.frac (8586384753967086505641722930634923634664255) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9eddb25a9a0181e3
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1667965226830392961 : Int) * (8586384753967086505641722930634923634664255 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-14321791193803739300076232122988836233297037372194362950309055 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH3) = N3.frac (-14321791193803739300076232122988836233297037372194362950309055) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-14321791193803739300076232122988836233297037372194362950309055 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17746120078774665478708894519263866755599701608202635143070111813 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH3)) = N3.frac (17746120078774665478708894519263866755599701608202635143070111813) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17746120078774665478708894519263866755599701608202635143070111813 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17746120078774665478708894519263866755599701608202635143070111813 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH3)) = q11EdgeS000G039082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E2AtanDown ^ 2) 2 3 q11EdgeS000G039082E2AtanH3 q11EdgeS000G039082E2AtanH2 q11EdgeS000G039082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6baac689a3822f90 : q11EdgeS000G039082E2AtanH1 = N3.frac (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanH1_exact : hsum (-q11EdgeS000G039082E2AtanDown ^ 2) 1 5 = q11EdgeS000G039082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge8 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (-1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E2AtanH1 = N3.frac (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_6baac689a3822f90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E2AtanH2 = N3.frac (17746120078774665478708894519263866755599701608202635143070111813) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_1fc8db1a6957c90b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1667965226830392961 : Int) * (17746120078774665478708894519263866755599701608202635143070111813 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-29599911202552775906744327153683678243525936913950171329358329468472463516998148293 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH2) = N3.frac (-29599911202552775906744327153683678243525936913950171329358329468472463516998148293) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-29599911202552775906744327153683678243525936913950171329358329468472463516998148293 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH2)) = N3.frac (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH2)) = q11EdgeS000G039082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E2AtanDown ^ 2) 1 4 q11EdgeS000G039082E2AtanH2 q11EdgeS000G039082E2AtanH1 q11EdgeS000G039082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_40de668c07dc3c68 : q11EdgeS000G039082E2AtanH0 = N3.frac (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanH0_exact : hsum (-q11EdgeS000G039082E2AtanDown ^ 2) 0 6 = q11EdgeS000G039082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge8 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (-1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E2AtanH0 = N3.frac (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_40de668c07dc3c68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E2AtanH1 = N3.frac (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_6baac689a3822f90
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1667965226830392961 : Int) * (8735175754893998305780671697772739513834520543965819934318467191033224604498688630587 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-14569969409415116950106912669073506547514528455692339761539915182316855138694847827128395940232174098107 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH1) = N3.frac (-14569969409415116950106912669073506547514528455692339761539915182316855138694847827128395940232174098107) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-14569969409415116950106912669073506547514528455692339761539915182316855138694847827128395940232174098107 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH1)) = N3.frac (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082E2AtanDown ^ 2)) * q11EdgeS000G039082E2AtanH1)) = q11EdgeS000G039082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E2AtanDown ^ 2) 0 5 q11EdgeS000G039082E2AtanH1 q11EdgeS000G039082E2AtanH0 q11EdgeS000G039082E2AtanH1_exact hBridge33
theorem q11EdgeS000G039082E2AtanP0_exact : (q11EdgeS000G039082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85afeaeb9fe09306 : q11EdgeS000G039082E2AtanP1 = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanP1_exact : (q11EdgeS000G039082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G039082E2AtanP1 = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_85afeaeb9fe09306
  have hBridge2 : q11EdgeS000G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge10 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1667965226830392961 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E2AtanP0 * (q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1667965226830392961 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1667965226830392961 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E2AtanP0 * (q11EdgeS000G039082E2AtanDown ^ 2)) = q11EdgeS000G039082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2AtanDown ^ 2) 0 q11EdgeS000G039082E2AtanP0 q11EdgeS000G039082E2AtanP1 q11EdgeS000G039082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f7a8c1b3c2dbb49 : q11EdgeS000G039082E2AtanP2 = N3.frac (2782107997915364242415900841678347521) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanP2_exact : (q11EdgeS000G039082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G039082E2AtanP2 = N3.frac (2782107997915364242415900841678347521) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5f7a8c1b3c2dbb49
  have hBridge2 : q11EdgeS000G039082E2AtanP1 = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_85afeaeb9fe09306
  have hBridge3 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge10 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1667965226830392961 : Int) * (1667965226830392961 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2782107997915364242415900841678347521 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E2AtanP1 * (q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (2782107997915364242415900841678347521) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2782107997915364242415900841678347521 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2782107997915364242415900841678347521 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E2AtanP1 * (q11EdgeS000G039082E2AtanDown ^ 2)) = q11EdgeS000G039082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2AtanDown ^ 2) 1 q11EdgeS000G039082E2AtanP1 q11EdgeS000G039082E2AtanP2 q11EdgeS000G039082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_01b0f88737c28de5 : q11EdgeS000G039082E2AtanP3 = N3.frac (4640459397809550945684277974036876835574979953550199681) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanP3_exact : (q11EdgeS000G039082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G039082E2AtanP3 = N3.frac (4640459397809550945684277974036876835574979953550199681) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_01b0f88737c28de5
  have hBridge2 : q11EdgeS000G039082E2AtanP2 = N3.frac (2782107997915364242415900841678347521) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5f7a8c1b3c2dbb49
  have hBridge3 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge10 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2782107997915364242415900841678347521 : Int) * (1667965226830392961 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (4640459397809550945684277974036876835574979953550199681 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E2AtanP2 * (q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (4640459397809550945684277974036876835574979953550199681) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4640459397809550945684277974036876835574979953550199681 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (4640459397809550945684277974036876835574979953550199681 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E2AtanP2 * (q11EdgeS000G039082E2AtanDown ^ 2)) = q11EdgeS000G039082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2AtanDown ^ 2) 2 q11EdgeS000G039082E2AtanP2 q11EdgeS000G039082E2AtanP3 q11EdgeS000G039082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_314b081d31364a13 : q11EdgeS000G039082E2AtanP4 = N3.frac (7740124912064636367824140359478359161391549556854246054408485681246845441) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanP4_exact : (q11EdgeS000G039082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G039082E2AtanP4 = N3.frac (7740124912064636367824140359478359161391549556854246054408485681246845441) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_314b081d31364a13
  have hBridge2 : q11EdgeS000G039082E2AtanP3 = N3.frac (4640459397809550945684277974036876835574979953550199681) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_01b0f88737c28de5
  have hBridge3 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge10 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4640459397809550945684277974036876835574979953550199681 : Int) * (1667965226830392961 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (7740124912064636367824140359478359161391549556854246054408485681246845441 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E2AtanP3 * (q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (7740124912064636367824140359478359161391549556854246054408485681246845441) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7740124912064636367824140359478359161391549556854246054408485681246845441 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (7740124912064636367824140359478359161391549556854246054408485681246845441 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E2AtanP3 * (q11EdgeS000G039082E2AtanDown ^ 2)) = q11EdgeS000G039082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2AtanDown ^ 2) 3 q11EdgeS000G039082E2AtanP3 q11EdgeS000G039082E2AtanP4 q11EdgeS000G039082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5e867b54c2a0fbf : q11EdgeS000G039082E2AtanP5 = N3.frac (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanP5_exact : (q11EdgeS000G039082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G039082E2AtanP5 = N3.frac (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_c5e867b54c2a0fbf
  have hBridge2 : q11EdgeS000G039082E2AtanP4 = N3.frac (7740124912064636367824140359478359161391549556854246054408485681246845441) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_314b081d31364a13
  have hBridge3 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge10 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7740124912064636367824140359478359161391549556854246054408485681246845441 : Int) * (1667965226830392961 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E2AtanP4 * (q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E2AtanP4 * (q11EdgeS000G039082E2AtanDown ^ 2)) = q11EdgeS000G039082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2AtanDown ^ 2) 4 q11EdgeS000G039082E2AtanP4 q11EdgeS000G039082E2AtanP5 q11EdgeS000G039082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_50074b179b3931d9 : q11EdgeS000G039082E2AtanP6 = N3.frac (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanP6_exact : (q11EdgeS000G039082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G039082E2AtanP6 = N3.frac (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_50074b179b3931d9
  have hBridge2 : q11EdgeS000G039082E2AtanP5 = N3.frac (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_c5e867b54c2a0fbf
  have hBridge3 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1291497281 : Int) * (-1291497281 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1667965226830392961 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E2AtanDown ^ 2) = (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanDown) := pow_two q11EdgeS000G039082E2AtanDown
  have hBridge10 : (q11EdgeS000G039082E2AtanDown ^ 2) = N3.frac (1667965226830392961) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12910259204647466570104829419818815621126465510537998086095493342181488046161304823661340801 : Int) * (1667965226830392961 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E2AtanP5 * (q11EdgeS000G039082E2AtanDown ^ 2)) = N3.frac (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E2AtanP5 * (q11EdgeS000G039082E2AtanDown ^ 2)) = q11EdgeS000G039082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E2AtanDown ^ 2) 5 q11EdgeS000G039082E2AtanP5 q11EdgeS000G039082E2AtanP6 q11EdgeS000G039082E2AtanP5_exact hBridge19
def q11EdgeS000G039082E2AtanSeries : QI := ⟨((-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609 : Rat) / (45045 * 2 ^ 442)), ((-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS000G039082E2AtanShifted : QI := ⟨((8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671 : Rat) / (4295825958251953125 * 2 ^ 442)), ((8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS000G039082E2AtanPositive : QI := ⟨((68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983 : Rat) / (4295825958251953125 * 2 ^ 442)), ((68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS000G039082E2AtanValue : QI := ⟨((1540252585427 : Rat) / 1099511627776), ((1540252585429 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ce4da8eecdac5934 : q11EdgeS000G039082E2AtanSeries.lo = N3.frac (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91770a14ebe3d3e8 : q11EdgeS000G039082E2AtanSeries.hi = N3.frac (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanSeries_exact : atser q11EdgeS000G039082E2AtanRatio = q11EdgeS000G039082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082E2AtanRatio q11EdgeS000G039082E2AtanDown q11EdgeS000G039082E2AtanUp q11EdgeS000G039082E2AtanH0 q11EdgeS000G039082E2AtanP6 q11EdgeS000G039082E2AtanSeries
    q11EdgeS000G039082E2AtanDown_exact q11EdgeS000G039082E2AtanUp_exact q11EdgeS000G039082E2AtanH0_exact q11EdgeS000G039082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E2AtanDown = N3.frac (-1291497281) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G039082E2AtanUp = N3.frac (-82655825983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082E2AtanH0 = N3.frac (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_40de668c07dc3c68
  have hBridge7 : q11EdgeS000G039082E2AtanP6 = N3.frac (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_50074b179b3931d9
  have hInt8 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1291497281 : Int) * 1 < (0 : Int) * 17179869184 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291497280 rfl
  have hBridge11 : q11EdgeS000G039082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1291497281 : Int) * (7746145562236676472631430589500585917143987119462368298666922319657221978500562827917612118245886482065733 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (-10004125931858883942880163521480233859898350650284670839548926100475515037246917349225266942727212881022549432771973 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanH0) = N3.frac (-10004125931858883942880163521480233859898350650284670839548926100475515037246917349225266942727212881022549432771973) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G039082E2AtanDown) = N3.frac (1291497281) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1291497281) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1291497281 : Int) * (21533863422718980196157061373217403058867793807005977210021861943798410687101611290691169052746709674972501761 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (27810926059866916550429691412460402272408838640216858317491200650973022214513072752646545442333721126923379774099211841 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G039082E2AtanDown) * q11EdgeS000G039082E2AtanP6) = N3.frac (27810926059866916550429691412460402272408838640216858317491200650973022214513072752646545442333721126923379774099211841) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27810926059866916550429691412460402272408838640216858317491200650973022214513072752646545442333721126923379774099211841 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (27810926059866916550429691412460402272408838640216858317491200650973022214513072752646545442333721126923379774099211841 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G039082E2AtanDown) * q11EdgeS000G039082E2AtanP6) / (13 : Rat)) = N3.frac (27810926059866916550429691412460402272408838640216858317491200650973022214513072752646545442333721126923379774099211841) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-10004125931858883942880163521480233859898350650284670839548926100475515037246917349225266942727212881022549432771973 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (27810926059866916550429691412460402272408838640216858317491200650973022214513072752646545442333721126923379774099211841 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanH0) - (((-q11EdgeS000G039082E2AtanDown) * q11EdgeS000G039082E2AtanP6) / (13 : Rat))) = N3.frac (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-10004125931858883942880163521480233859898350650284670839548926100475515037246917349225266942727212881022549432771973 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (27810926059866916550429691412460402272408838640216858317491200650973022214513072752646545442333721126923379774099211841 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-38385058555201581532347403387884936604570083305402479996718750571657809050877441176268232931064424068339574098906521091280770032975911479 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanH0) + (((-q11EdgeS000G039082E2AtanDown) * q11EdgeS000G039082E2AtanP6) / (13 : Rat))) = N3.frac (-38385058555201581532347403387884936604570083305402479996718750571657809050877441176268232931064424068339574098906521091280770032975911479) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-82655825983 : Int) * 17179869184 - (-1291497281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge44 : (q11EdgeS000G039082E2AtanUp - q11EdgeS000G039082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-38385058555201581532347403387884936604570083305402479996718750571657809050877441176268232931064424068339574098906521091280770032975911479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanH0) + (((-q11EdgeS000G039082E2AtanDown) * q11EdgeS000G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G039082E2AtanUp - q11EdgeS000G039082E2AtanDown)) = N3.frac (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G039082E2AtanSeries.lo = N3.frac (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ce4da8eecdac5934
  have hBridge53 : q11EdgeS000G039082E2AtanSeries.hi = N3.frac (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_91770a14ebe3d3e8
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanH0) - (((-q11EdgeS000G039082E2AtanDown) * q11EdgeS000G039082E2AtanP6) / (13 : Rat))) = q11EdgeS000G039082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G039082E2AtanDown * q11EdgeS000G039082E2AtanH0) + (((-q11EdgeS000G039082E2AtanDown) * q11EdgeS000G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G039082E2AtanUp - q11EdgeS000G039082E2AtanDown)) = q11EdgeS000G039082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c3723ba0c91d8f7b : q11EdgeS000G039082E2AtanShifted.lo = N3.frac (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_babfe2f614a3b216 : q11EdgeS000G039082E2AtanShifted.hi = N3.frac (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanShifted_exact : atanS q11EdgeS000G039082E2AtanReduced = q11EdgeS000G039082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082E2AtanReduced q11EdgeS000G039082E2AtanRatio q11EdgeS000G039082E2AtanIndex q11EdgeS000G039082E2AtanSeries q11EdgeS000G039082E2AtanShifted
    q11EdgeS000G039082E2AtanIndex_exact q11EdgeS000G039082E2AtanRatio_exact q11EdgeS000G039082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G039082E2AtanSeries.lo = N3.frac (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ce4da8eecdac5934
  have hBridge9 : q11EdgeS000G039082E2AtanSeries.hi = N3.frac (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_91770a14ebe3d3e8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-38385058555201774262064998265616631082331571655990227789970527274485949264897952419312179506658599908899489471593930670302604540513969609 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G039082E2AtanSeries.lo) = N3.frac (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-38385058554736311749313704198200733088158580625885753606966781079115980848015947287733238484616054568585558864438400057754720389619423799 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G039082E2AtanSeries.hi) = N3.frac (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G039082E2AtanShifted.lo = N3.frac (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c3723ba0c91d8f7b
  have hBridge21 : q11EdgeS000G039082E2AtanShifted.hi = N3.frac (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_babfe2f614a3b216
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G039082E2AtanSeries.lo) = q11EdgeS000G039082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G039082E2AtanSeries.hi) = q11EdgeS000G039082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G039082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fe21d7e6401e07a8 : q11EdgeS000G039082E2AtanPositive.lo = N3.frac (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cb42da241d284c6 : q11EdgeS000G039082E2AtanPositive.hi = N3.frac (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E2AtanPositive_exact : atanP q11EdgeS000G039082E2AtanMagnitude = q11EdgeS000G039082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082E2AtanMagnitude q11EdgeS000G039082E2AtanReduced q11EdgeS000G039082E2AtanShifted q11EdgeS000G039082E2AtanPositive
    q11EdgeS000G039082E2AtanReduced_exact q11EdgeS000G039082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E2AtanMagnitude = N3.frac (2022126100500647288801) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (2022126100500647288801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1675129350650647288800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082E2AtanShifted.lo = N3.frac (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c3723ba0c91d8f7b
  have hBridge24 : q11EdgeS000G039082E2AtanShifted.hi = N3.frac (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_babfe2f614a3b216
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) - (8291107425028195406163216990875542572572008694592803154704340341919490893913200997387259692546323191458154662752247239289779318595115196325661788897657 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082E2AtanShifted.hi) = N3.frac (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) - (8291107424983805441699560265906380978066907240663681844869384252232145772512833110865985813022958110069579659282129016420690547805075520180894784257671 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082E2AtanShifted.lo) = N3.frac (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082E2AtanPositive.lo = N3.frac (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fe21d7e6401e07a8
  have hBridge46 : q11EdgeS000G039082E2AtanPositive.hi = N3.frac (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1cb42da241d284c6
  have hInt47 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082E2AtanShifted.hi) = q11EdgeS000G039082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082E2AtanShifted.lo) = q11EdgeS000G039082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082E2AtanValue_exact : atanI q11EdgeS000G039082E2AtanArgument = q11EdgeS000G039082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082E2AtanArgument q11EdgeS000G039082E2AtanMagnitude q11EdgeS000G039082E2AtanPositive q11EdgeS000G039082E2AtanValue
    q11EdgeS000G039082E2AtanMagnitude_exact q11EdgeS000G039082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E2AtanArgument = N3.frac (2022126100500647288801) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (2022126100500647288801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022126100500647288801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082E2AtanPositive.lo = N3.frac (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fe21d7e6401e07a8
  have hBridge10 : q11EdgeS000G039082E2AtanPositive.hi = N3.frac (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1cb42da241d284c6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1540252585427 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) ≤ (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2890911909267208868625141644056625425907378307792493133804456439162246967125462481590378841250759176916395767810757000818230792327084654192490664951808 rfl
  have hInt13 : (68343447326540192247703358148430192714880256130403792616886444526352840902105782377850139693471879604009303561851993103997055854480909913752350880398983 : Int) * 1099511627776 < ((1540252585427 : Int)+1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45896160892167207283605196998414157941785710778263623127349548525207134599321571186314170816155868672848052317250346082399011762040915345807509335048191 rfl
  have hBridge14 : (rdn q11EdgeS000G039082E2AtanPositive.lo) = N3.frac (1540252585427) 1099511627776 := root129_rdn_cert (1540252585427 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1540252585429 : Int)-1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) < (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2911121460396562332183667834108430072220557063408662505243835485514408487897940178824618311936991765703406093829612703699371880767343890076121677430783 rfl
  have hInt17 : (68343447326584582212410950237406526390146509277545267843559866061470466604811920289193260480827479853737401313609144466114966865696255105313204097810809 : Int) * 1099511627776 ≤ (1540252585429 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45875951341037853820046670808362353295472532022647453755910169478854973078549093489079931345469636084061041991231490379517870673600656109923878322569216 rfl
  have hBridge18 : (rup q11EdgeS000G039082E2AtanPositive.hi) = N3.frac (1540252585429) 1099511627776 := root129_rup_cert (1540252585429 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082E2AtanValue.lo = N3.frac (1540252585427) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G039082E2AtanValue.hi = N3.frac (1540252585429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1540252585427 : Int) * 1099511627776 = (1540252585427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082E2AtanPositive.lo) = q11EdgeS000G039082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1540252585429 : Int) * 1099511627776 = (1540252585429 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082E2AtanPositive.hi) = q11EdgeS000G039082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082E2 : EV := ⟨⟨((-183403625573 : Rat) / 274877906944), ((-733614501709 : Rat) / 1099511627776)⟩, ⟨((-1960859722163 : Rat) / 2199023255552), ((-1960859719283 : Rat) / 2199023255552)⟩, ⟨((1540252585427 : Rat) / 1099511627776), ((1540252585429 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G039082E2AtU_exact : edge q11EdgeS000G039082E2U q11EdgeS000G039082Y = q11EdgeS000G039082E2 := by
  refine q11Edge082_exact q11EdgeS000G039082E2U q11EdgeS000G039082Y q11EdgeS000G039082E2LogArgument q11EdgeS000G039082E2AtanArgument q11EdgeS000G039082E2LogValue q11EdgeS000G039082E2AtanValue q11EdgeS000G039082E2
    q11EdgeS000G039082E2LogArgument_exact q11EdgeS000G039082E2AtanArgument_exact q11EdgeS000G039082E2LogValue_exact q11EdgeS000G039082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E2U = N3.frac (2022126100500647288801) (5004592084224422245000) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (5004592084224422245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5004592084224422244999 rfl
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (2022126100500647288801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022126100500647288801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082E2LogValue.lo = N3.frac (-1960859722163) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G039082E2LogValue.hi = N3.frac (-1960859719283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1960859722163 : Int) * (2199023255552 : Int) = (-1960859722163 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.lo) = N3.frac (-1960859722163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1960859719283 : Int) * (2199023255552 : Int) = (-1960859719283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.hi) = N3.frac (-1960859719283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082E2AtanValue.lo = N3.frac (1540252585427) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G039082E2AtanValue.hi = N3.frac (1540252585429) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1960859722163 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4159882977715 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4159882977715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2022126100500647288801 : Int) * (-4159882977715 : Int) * (2201042875552191597237237710848000 : Int) = (-1682361588853170799204489090413943 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1682361588853170799204489090413943) (2201042875552191597237237710848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (1540252585427 : Int) * (8597823732625748426707959808 : Int) = (835097876705044491306171875 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.lo) = N3.frac (835097876705044491306171875) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1682361588853170799204489090413943 : Int) * 8597823732625748426707959808 + (835097876705044491306171875 : Int) * 2201042875552191597237237710848000) * (2201042875552191597237237710848000 : Int) = (-1468576532416679409430109090413943 : Int) * 2201042875552191597237237710848000 * 8597823732625748426707959808 := rfl
  have hBridge57 : ((q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.lo)) = N3.frac (-1468576532416679409430109090413943) (2201042875552191597237237710848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1960859719283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4159882974835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4159882974835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2022126100500647288801 : Int) * (-4159882974835 : Int) * (2201042875552191597237237710848000 : Int) = (-1682361587688426165316116252064567 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1682361587688426165316116252064567) (2201042875552191597237237710848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (1540252585429 : Int) * (8597823732625748426707959808 : Int) = (835097876706128856149453125 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.hi) = N3.frac (835097876706128856149453125) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1682361587688426165316116252064567 : Int) * 8597823732625748426707959808 + (835097876706128856149453125 : Int) * 2201042875552191597237237710848000) * (2201042875552191597237237710848000 : Int) = (-1468576531251657178141856252064567 : Int) * 2201042875552191597237237710848000 * 8597823732625748426707959808 := rfl
  have hBridge77 : ((q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.hi)) = N3.frac (-1468576531251657178141856252064567) (2201042875552191597237237710848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2201042875552191597237237710848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-733614502292 : Int) * 2201042875552191597237237710848000 ≤ (-1468576532416679409430109090413943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476724721779054986359703687135232 rfl
  have hInt80 : (-1468576532416679409430109090413943 : Int) * 1099511627776 < ((-733614502292 : Int)+1) * 2201042875552191597237237710848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1724318153773136610877534023712767 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.lo))) = N3.frac (-733614502292) 1099511627776 := root129_rdn_cert (-733614502292 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2201042875552191597237237710848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-733614501709 : Int)-1) * 2201042875552191597237237710848000 < (-1468576531251657178141856252064567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425261069377981154861958727467007 rfl
  have hInt84 : (-1468576531251657178141856252064567 : Int) * 1099511627776 ≤ (-733614501709 : Int) * 2201042875552191597237237710848000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1775781806174210442375278983380992 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.hi))) = N3.frac (-733614501709) 1099511627776 := root129_rup_cert (-733614501709 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082E2.g.lo = N3.frac (-183403625573) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-733614502292 : Int) * 274877906944 = (-183403625573 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.lo))) = q11EdgeS000G039082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082E2.g.hi = N3.frac (-733614501709) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-733614501709 : Int) * 1099511627776 = (-733614501709 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E2AtanValue.hi))) = q11EdgeS000G039082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082E2.l.lo = N3.frac (-1960859722163) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1960859722163 : Int) * 2199023255552 = (-1960859722163 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.lo) = q11EdgeS000G039082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082E2.l.hi = N3.frac (-1960859719283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1960859719283 : Int) * 2199023255552 = (-1960859719283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E2LogValue.hi) = q11EdgeS000G039082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082E2.a.lo = N3.frac (1540252585427) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1540252585427 : Int) * 1099511627776 = (1540252585427 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G039082E2AtanValue.lo = q11EdgeS000G039082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082E2.a.hi = N3.frac (1540252585429) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1540252585429 : Int) * 1099511627776 = (1540252585429 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G039082E2AtanValue.hi = q11EdgeS000G039082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082E2_exact : edge (q11EdgeS000G039082X - 2) q11EdgeS000G039082Y = q11EdgeS000G039082E2 := by
  rw [q11EdgeS000G039082E2U_exact]
  exact q11EdgeS000G039082E2AtU_exact

end Li2Lean.P0.Q11Data
end
