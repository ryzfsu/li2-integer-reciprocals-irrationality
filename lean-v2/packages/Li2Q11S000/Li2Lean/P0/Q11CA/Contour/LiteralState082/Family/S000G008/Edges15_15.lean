/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082E2U : Rat := ((2031543039241425770129 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082E2LogArgument : Rat := ((4132739504054681167442354566544380748676641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082E2AtanArgument : Rat := ((2031543039241425770129 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082E2U_exact : q11EdgeS000G008082X - 2 = q11EdgeS000G008082E2U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 1 - (2 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (2031543039241425770129 : Int) * 5000212520118395605000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082X - (2 : Rat)) = N3.frac (2031543039241425770129) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082E2U = N3.frac (2031543039241425770129) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2031543039241425770129 : Int) * 5000212520118395605000 = (2031543039241425770129 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X - (2 : Rat)) = q11EdgeS000G008082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082E2LogArgument_exact : q11EdgeS000G008082E2U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082E2LogArgument := by
  have hBridge1 : q11EdgeS000G008082E2U = N3.frac (2031543039241425770129) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2031543039241425770129 : Int) * (2031543039241425770129 : Int) * (25002125246348756772881966719283316025000000 : Int) = (4127167120290289206539854566544380748676641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082E2U * q11EdgeS000G008082E2U) = N3.frac (4127167120290289206539854566544380748676641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2U ^ 2) = (q11EdgeS000G008082E2U * q11EdgeS000G008082E2U) := pow_two q11EdgeS000G008082E2U
  have hBridge8 : (q11EdgeS000G008082E2U ^ 2) = N3.frac (4127167120290289206539854566544380748676641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4127167120290289206539854566544380748676641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (4132739504054681167442354566544380748676641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082E2U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (4132739504054681167442354566544380748676641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082E2LogArgument = N3.frac (4132739504054681167442354566544380748676641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4132739504054681167442354566544380748676641 : Int) * 25002125246348756772881966719283316025000000 = (4132739504054681167442354566544380748676641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082E2U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082E2AtanArgument_exact : q11EdgeS000G008082E2U / q11EdgeS000G008082Y = q11EdgeS000G008082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G008082E2U = N3.frac (2031543039241425770129) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2031543039241425770129 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (2031543039241425770129 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082E2U / q11EdgeS000G008082Y) = N3.frac (2031543039241425770129) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082E2AtanArgument = N3.frac (2031543039241425770129) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2031543039241425770129 : Int) * 74648400950000000000 = (2031543039241425770129 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082E2U / q11EdgeS000G008082Y) = q11EdgeS000G008082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082E2LogK : Int := -3
def q11EdgeS000G008082E2LogDown : Rat := ((1453954844079 : Rat) / 1099511627776)
def q11EdgeS000G008082E2LogUp : Rat := ((90872177755 : Rat) / 68719476736)
def q11EdgeS000G008082E2LogY : Rat := ((354443216303 : Rat) / 2553466471855)
theorem q11EdgeS000G008082E2LogK_exact : logRed q11EdgeS000G008082E2LogArgument = q11EdgeS000G008082E2LogK := by
  have hBridge1 : q11EdgeS000G008082E2LogArgument = N3.frac (4132739504054681167442354566544380748676641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (686891933123167082163008955511209668828961 : Int) * 4132739504054681167442354566544380748676641 + (-113540165048535684361341280539385062281477 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082E2LogArgument.num = (4132739504054681167442354566544380748676641 : Int) ∧ q11EdgeS000G008082E2LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (686891933123167082163008955511209668828961) (-113540165048535684361341280539385062281477) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4132739504054681167442354566544380748676641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4132739504054681167442354566544380748676641 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4132739504054681167442354566544380748676641 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125265655793594596610245839910414503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4132739504054681167442354566544380748676641 : Int) * 8 * (3125265655793594596610245839910414503125000 : Int) = (4132739504054681167442354566544380748676641 : Int) * 25002125246348756772881966719283316025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G008082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4132739504054681167442354566544380748676641) (3125265655793594596610245839910414503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3125265655793594596610245839910414503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125265655793594596610245839910414503124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4132739504054681167442354566544380748676641 : Int) * 3 ≤ (4 : Int) * 3125265655793594596610245839910414503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102844111010334884113919660008515766470077 rfl
  have hBridge43 : (q11EdgeS000G008082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3125265655793594596610245839910414503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125265655793594596610245839910414503124999 rfl
  have hInt46 : (2 : Int) * 3125265655793594596610245839910414503125000 ≤ (4132739504054681167442354566544380748676641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147687200576854309106572019812313239779923 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G008082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4132739504054681167442354566544380748676641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G008082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G008082E2LogDown_exact : rdn (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK) = q11EdgeS000G008082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G008082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G008082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G008082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G008082E2LogArgument = N3.frac (4132739504054681167442354566544380748676641) (25002125246348756772881966719283316025000000) := rfl
  have hInt11 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3125265655793594596610245839910414503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4132739504054681167442354566544380748676641 : Int) * 8 * (3125265655793594596610245839910414503125000 : Int) = (4132739504054681167442354566544380748676641 : Int) * 25002125246348756772881966719283316025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK) = N3.frac (4132739504054681167442354566544380748676641) (3125265655793594596610245839910414503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125265655793594596610245839910414503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1453954844079 : Int) * 3125265655793594596610245839910414503125000 ≤ (4132739504054681167442354566544380748676641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2511927805848392006553874104001470531105416 rfl
  have hInt19 : (4132739504054681167442354566544380748676641 : Int) * 1099511627776 < ((1453954844079 : Int)+1) * 3125265655793594596610245839910414503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613337849945202590056371735908943972019583 rfl
  have hBridge20 : (rdn (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK)) = N3.frac (1453954844079) 1099511627776 := root129_rdn_cert (1453954844079 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G008082E2LogDown = N3.frac (1453954844079) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1453954844079 : Int) * 1099511627776 = (1453954844079 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK)) = q11EdgeS000G008082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G008082E2LogUp_exact : rup (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK) = q11EdgeS000G008082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G008082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G008082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G008082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G008082E2LogArgument = N3.frac (4132739504054681167442354566544380748676641) (25002125246348756772881966719283316025000000) := rfl
  have hInt18 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125265655793594596610245839910414503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4132739504054681167442354566544380748676641 : Int) * 8 * (3125265655793594596610245839910414503125000 : Int) = (4132739504054681167442354566544380748676641 : Int) * 25002125246348756772881966719283316025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK) = N3.frac (4132739504054681167442354566544380748676641) (3125265655793594596610245839910414503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125265655793594596610245839910414503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1453954844080 : Int)-1) * 3125265655793594596610245839910414503125000 < (4132739504054681167442354566544380748676641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2511927805848392006553874104001470531105415 rfl
  have hInt26 : (4132739504054681167442354566544380748676641 : Int) * 1099511627776 ≤ (1453954844080 : Int) * 3125265655793594596610245839910414503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613337849945202590056371735908943972019584 rfl
  have hBridge27 : (rup (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK)) = N3.frac (1453954844080) 1099511627776 := root129_rup_cert (1453954844080 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G008082E2LogUp = N3.frac (90872177755) (68719476736) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453954844080 : Int) * 68719476736 = (90872177755 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G008082E2LogArgument / pow2z q11EdgeS000G008082E2LogK)) = q11EdgeS000G008082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G008082E2LogY_exact : logCoordinate q11EdgeS000G008082E2LogDown = q11EdgeS000G008082E2LogY := by
  have hBridge1 : q11EdgeS000G008082E2LogDown = N3.frac (1453954844079) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1453954844079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (354443216303 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082E2LogDown - (1 : Rat)) = N3.frac (354443216303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1453954844079 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2553466471855 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082E2LogDown + (1 : Rat)) = N3.frac (2553466471855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354443216303 : Int) * 1099511627776 * (2553466471855 : Int) = (354443216303 : Int) * 1099511627776 * (2553466471855 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082E2LogDown - (1 : Rat)) / (q11EdgeS000G008082E2LogDown + (1 : Rat))) = N3.frac (354443216303) (2553466471855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082E2LogDown = ((q11EdgeS000G008082E2LogDown - (1 : Rat)) / (q11EdgeS000G008082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082E2LogDown = N3.frac (354443216303) (2553466471855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt23 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354443216303 : Int) * 2553466471855 = (354443216303 : Int) * 2553466471855 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082E2LogDown = q11EdgeS000G008082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082E2LogH0 : Rat := ((747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092 : Rat) / 742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375)
def q11EdgeS000G008082E2LogH1 : Rat := ((38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813 : Rat) / 113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375)
def q11EdgeS000G008082E2LogH2 : Rat := ((3541421099650945513599777475600037647824976480102266584582816652637703139232 : Rat) / 17463106715785428036210392332866769352692111863571323124898707577541756609375)
def q11EdgeS000G008082E2LogH3 : Rat := ((388440332614804671752307491240760223719595050449773 : Rat) / 2678312131421492667047808463918747495789361997189375)
def q11EdgeS000G008082E2LogH4 : Rat := ((6622979199455706707585596 : Rat) / 58681719205988593564269225)
def q11EdgeS000G008082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082E2LogP1 : Rat := ((125629993583215244987809 : Rat) / 6520191022887621507141025)
def q11EdgeS000G008082E2LogP2 : Rat := ((15782895287718703630763481496864070896558620481 : Rat) / 42512890974944328048377912125694404695069238050625)
def q11EdgeS000G008082E2LogP3 : Rat := ((1982805033720658864945690717752197430970071451823222245388486702716129 : Rat) / 277192170091832191050958608458202688137970029580497192458709644087964390625)
def q11EdgeS000G008082E2LogP4 : Rat := ((249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361 : Rat) / 1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625)
def q11EdgeS000G008082E2LogP5 : Rat := ((31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049 : Rat) / 11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625)
def q11EdgeS000G008082E2LogP6 : Rat := ((3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641 : Rat) / 76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625)
theorem q11EdgeS000G008082E2LogH6_exact : hsum (q11EdgeS000G008082E2LogY ^ 2) 6 0 = q11EdgeS000G008082E2LogH6 := by
  have hBridge1 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt2 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge6 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge8 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082E2LogH5_exact : hsum (q11EdgeS000G008082E2LogY ^ 2) 5 1 = q11EdgeS000G008082E2LogH5 := by
  have hBridge1 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt2 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge6 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge8 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125629993583215244987809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6520191022887621507141025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH6)) = q11EdgeS000G008082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 5 0 q11EdgeS000G008082E2LogH6 q11EdgeS000G008082E2LogH5 q11EdgeS000G008082E2LogH6_exact hBridge32
theorem q11EdgeS000G008082E2LogH4_exact : hsum (q11EdgeS000G008082E2LogY ^ 2) 4 2 = q11EdgeS000G008082E2LogH4 := by
  have hBridge1 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt2 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge6 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge8 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E2LogH4 = N3.frac (6622979199455706707585596) (58681719205988593564269225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125629993583215244987809 : Int) * (1 : Int) * (6520191022887621507141025 : Int) = (11420908507565022271619 : Int) * 6520191022887621507141025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH5) = N3.frac (11420908507565022271619) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58681719205988593564269225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6520191022887621507141025 + (11420908507565022271619 : Int) * 9) * (58681719205988593564269225 : Int) = (6622979199455706707585596 : Int) * 9 * 6520191022887621507141025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH5)) = N3.frac (6622979199455706707585596) (58681719205988593564269225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58681719205988593564269225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58681719205988593564269225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6622979199455706707585596 : Int) * 58681719205988593564269225 = (6622979199455706707585596 : Int) * 58681719205988593564269225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH5)) = q11EdgeS000G008082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 4 1 q11EdgeS000G008082E2LogH5 q11EdgeS000G008082E2LogH4 q11EdgeS000G008082E2LogH5_exact hBridge32
theorem q11EdgeS000G008082E2LogH3_exact : hsum (q11EdgeS000G008082E2LogY ^ 2) 3 3 = q11EdgeS000G008082E2LogH3 := by
  have hBridge1 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt2 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge6 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge8 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E2LogH3 = N3.frac (388440332614804671752307491240760223719595050449773) (2678312131421492667047808463918747495789361997189375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E2LogH4 = N3.frac (6622979199455706707585596) (58681719205988593564269225) := rfl
  have hInt19 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58681719205988593564269225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382616018774498952435401209131249642255623142455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125629993583215244987809 : Int) * (6622979199455706707585596 : Int) * (382616018774498952435401209131249642255623142455625 : Int) = (832044834329388473843754587072940209138843999164 : Int) * 6520191022887621507141025 * 58681719205988593564269225 := rfl
  have hBridge23 : ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH4) = N3.frac (832044834329388473843754587072940209138843999164) (382616018774498952435401209131249642255623142455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382616018774498952435401209131249642255623142455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2678312131421492667047808463918747495789361997189375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 382616018774498952435401209131249642255623142455625 + (832044834329388473843754587072940209138843999164 : Int) * 7) * (2678312131421492667047808463918747495789361997189375 : Int) = (388440332614804671752307491240760223719595050449773 : Int) * 7 * 382616018774498952435401209131249642255623142455625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH4)) = N3.frac (388440332614804671752307491240760223719595050449773) (2678312131421492667047808463918747495789361997189375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2678312131421492667047808463918747495789361997189375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2678312131421492667047808463918747495789361997189375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (388440332614804671752307491240760223719595050449773 : Int) * 2678312131421492667047808463918747495789361997189375 = (388440332614804671752307491240760223719595050449773 : Int) * 2678312131421492667047808463918747495789361997189375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH4)) = q11EdgeS000G008082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 3 2 q11EdgeS000G008082E2LogH4 q11EdgeS000G008082E2LogH3 q11EdgeS000G008082E2LogH4_exact hBridge32
theorem q11EdgeS000G008082E2LogH2_exact : hsum (q11EdgeS000G008082E2LogY ^ 2) 2 4 = q11EdgeS000G008082E2LogH2 := by
  have hBridge1 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt2 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge6 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge8 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E2LogH2 = N3.frac (3541421099650945513599777475600037647824976480102266584582816652637703139232) (17463106715785428036210392332866769352692111863571323124898707577541756609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E2LogH3 = N3.frac (388440332614804671752307491240760223719595050449773) (2678312131421492667047808463918747495789361997189375) := rfl
  have hInt19 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2678312131421492667047808463918747495789361997189375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125629993583215244987809 : Int) * (388440332614804671752307491240760223719595050449773 : Int) * (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) = (48799756493859906357699009026683777286554107388001959603075137129351817357 : Int) * 6520191022887621507141025 * 2678312131421492667047808463918747495789361997189375 := rfl
  have hBridge23 : ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH3) = N3.frac (48799756493859906357699009026683777286554107388001959603075137129351817357) (17463106715785428036210392332866769352692111863571323124898707577541756609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17463106715785428036210392332866769352692111863571323124898707577541756609375 + (48799756493859906357699009026683777286554107388001959603075137129351817357 : Int) * 5) * (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) = (3541421099650945513599777475600037647824976480102266584582816652637703139232 : Int) * 5 * 17463106715785428036210392332866769352692111863571323124898707577541756609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH3)) = N3.frac (3541421099650945513599777475600037647824976480102266584582816652637703139232) (17463106715785428036210392332866769352692111863571323124898707577541756609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3541421099650945513599777475600037647824976480102266584582816652637703139232 : Int) * 17463106715785428036210392332866769352692111863571323124898707577541756609375 = (3541421099650945513599777475600037647824976480102266584582816652637703139232 : Int) * 17463106715785428036210392332866769352692111863571323124898707577541756609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH3)) = q11EdgeS000G008082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 2 3 q11EdgeS000G008082E2LogH3 q11EdgeS000G008082E2LogH2 q11EdgeS000G008082E2LogH3_exact hBridge32
theorem q11EdgeS000G008082E2LogH1_exact : hsum (q11EdgeS000G008082E2LogY ^ 2) 1 5 = q11EdgeS000G008082E2LogH1 := by
  have hBridge1 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt2 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge6 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge8 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E2LogH1 = N3.frac (38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813) (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E2LogH2 = N3.frac (3541421099650945513599777475600037647824976480102266584582816652637703139232) (17463106715785428036210392332866769352692111863571323124898707577541756609375) := rfl
  have hInt19 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17463106715785428036210392332866769352692111863571323124898707577541756609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125629993583215244987809 : Int) * (3541421099650945513599777475600037647824976480102266584582816652637703139232 : Int) * (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) = (444908710024611361554843586631090776117250852000839706302719906905011981843323000148153752869622688 : Int) * 6520191022887621507141025 * 17463106715785428036210392332866769352692111863571323124898707577541756609375 := rfl
  have hBridge23 : ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH2) = N3.frac (444908710024611361554843586631090776117250852000839706302719906905011981843323000148153752869622688) (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 + (444908710024611361554843586631090776117250852000839706302719906905011981843323000148153752869622688 : Int) * 3) * (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) = (38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813 : Int) * 3 * 113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH2)) = N3.frac (38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813) (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813 : Int) * 113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 = (38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813 : Int) * 113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH2)) = q11EdgeS000G008082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 1 4 q11EdgeS000G008082E2LogH2 q11EdgeS000G008082E2LogH1 q11EdgeS000G008082E2LogH2_exact hBridge32
theorem q11EdgeS000G008082E2LogH0_exact : hsum (q11EdgeS000G008082E2LogY ^ 2) 0 6 = q11EdgeS000G008082E2LogH0 := by
  have hBridge1 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt2 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge6 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge8 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E2LogH0 = N3.frac (747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092) (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E2LogH1 = N3.frac (38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813) (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375) := rfl
  have hInt19 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125629993583215244987809 : Int) * (38399172590022172249073546232827858794762209960293490667284286278957617368701592874952645104190325813 : Int) * (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) = (4824087806085260218914845300346009257900035981664444082643552544034922079434201956245933186884835061654773008193434923013717 : Int) * 6520191022887621507141025 * 113862791639992682662556107938590304055934877324877952882944699116157816160574809624413474053962109375 := rfl
  have hBridge23 : ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH1) = N3.frac (4824087806085260218914845300346009257900035981664444082643552544034922079434201956245933186884835061654773008193434923013717) (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 + (4824087806085260218914845300346009257900035981664444082643552544034922079434201956245933186884835061654773008193434923013717 : Int) * 1) * (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) = (747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092 : Int) * 1 * 742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH1)) = N3.frac (747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092) (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092 : Int) * 742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 = (747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092 : Int) * 742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082E2LogY ^ 2) * q11EdgeS000G008082E2LogH1)) = q11EdgeS000G008082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 0 5 q11EdgeS000G008082E2LogH1 q11EdgeS000G008082E2LogH0 q11EdgeS000G008082E2LogH1_exact hBridge32
theorem q11EdgeS000G008082E2LogP0_exact : (q11EdgeS000G008082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082E2LogP0 := by
  have hBridge1 : q11EdgeS000G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082E2LogP1_exact : (q11EdgeS000G008082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082E2LogP1 := by
  have hBridge1 : q11EdgeS000G008082E2LogP1 = N3.frac (125629993583215244987809) (6520191022887621507141025) := rfl
  have hBridge2 : q11EdgeS000G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt4 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge8 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge10 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125629993583215244987809 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 1 * 6520191022887621507141025 := rfl
  have hBridge15 : (q11EdgeS000G008082E2LogP0 * (q11EdgeS000G008082E2LogY ^ 2)) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125629993583215244987809 : Int) * 6520191022887621507141025 = (125629993583215244987809 : Int) * 6520191022887621507141025 := rfl
  have hBridge19 : (q11EdgeS000G008082E2LogP0 * (q11EdgeS000G008082E2LogY ^ 2)) = q11EdgeS000G008082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 0 q11EdgeS000G008082E2LogP0 q11EdgeS000G008082E2LogP1 q11EdgeS000G008082E2LogP0_exact hBridge19
theorem q11EdgeS000G008082E2LogP2_exact : (q11EdgeS000G008082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082E2LogP2 := by
  have hBridge1 : q11EdgeS000G008082E2LogP2 = N3.frac (15782895287718703630763481496864070896558620481) (42512890974944328048377912125694404695069238050625) := rfl
  have hBridge2 : q11EdgeS000G008082E2LogP1 = N3.frac (125629993583215244987809) (6520191022887621507141025) := rfl
  have hBridge3 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt4 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge8 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge10 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge9.trans hBridge8
  have hInt11 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42512890974944328048377912125694404695069238050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125629993583215244987809 : Int) * (125629993583215244987809 : Int) * (42512890974944328048377912125694404695069238050625 : Int) = (15782895287718703630763481496864070896558620481 : Int) * 6520191022887621507141025 * 6520191022887621507141025 := rfl
  have hBridge15 : (q11EdgeS000G008082E2LogP1 * (q11EdgeS000G008082E2LogY ^ 2)) = N3.frac (15782895287718703630763481496864070896558620481) (42512890974944328048377912125694404695069238050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42512890974944328048377912125694404695069238050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42512890974944328048377912125694404695069238050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15782895287718703630763481496864070896558620481 : Int) * 42512890974944328048377912125694404695069238050625 = (15782895287718703630763481496864070896558620481 : Int) * 42512890974944328048377912125694404695069238050625 := rfl
  have hBridge19 : (q11EdgeS000G008082E2LogP1 * (q11EdgeS000G008082E2LogY ^ 2)) = q11EdgeS000G008082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 1 q11EdgeS000G008082E2LogP1 q11EdgeS000G008082E2LogP2 q11EdgeS000G008082E2LogP1_exact hBridge19
theorem q11EdgeS000G008082E2LogP3_exact : (q11EdgeS000G008082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082E2LogP3 := by
  have hBridge1 : q11EdgeS000G008082E2LogP3 = N3.frac (1982805033720658864945690717752197430970071451823222245388486702716129) (277192170091832191050958608458202688137970029580497192458709644087964390625) := rfl
  have hBridge2 : q11EdgeS000G008082E2LogP2 = N3.frac (15782895287718703630763481496864070896558620481) (42512890974944328048377912125694404695069238050625) := rfl
  have hBridge3 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt4 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge8 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge10 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge9.trans hBridge8
  have hInt11 : (42512890974944328048377912125694404695069238050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (277192170091832191050958608458202688137970029580497192458709644087964390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15782895287718703630763481496864070896558620481 : Int) * (125629993583215244987809 : Int) * (277192170091832191050958608458202688137970029580497192458709644087964390625 : Int) = (1982805033720658864945690717752197430970071451823222245388486702716129 : Int) * 42512890974944328048377912125694404695069238050625 * 6520191022887621507141025 := rfl
  have hBridge15 : (q11EdgeS000G008082E2LogP2 * (q11EdgeS000G008082E2LogY ^ 2)) = N3.frac (1982805033720658864945690717752197430970071451823222245388486702716129) (277192170091832191050958608458202688137970029580497192458709644087964390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277192170091832191050958608458202688137970029580497192458709644087964390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277192170091832191050958608458202688137970029580497192458709644087964390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1982805033720658864945690717752197430970071451823222245388486702716129 : Int) * 277192170091832191050958608458202688137970029580497192458709644087964390625 = (1982805033720658864945690717752197430970071451823222245388486702716129 : Int) * 277192170091832191050958608458202688137970029580497192458709644087964390625 := rfl
  have hBridge19 : (q11EdgeS000G008082E2LogP2 * (q11EdgeS000G008082E2LogY ^ 2)) = q11EdgeS000G008082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 2 q11EdgeS000G008082E2LogP2 q11EdgeS000G008082E2LogP3 q11EdgeS000G008082E2LogP2_exact hBridge19
theorem q11EdgeS000G008082E2LogP4_exact : (q11EdgeS000G008082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082E2LogP4 := by
  have hBridge1 : q11EdgeS000G008082E2LogP4 = N3.frac (249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361) (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625) := rfl
  have hBridge2 : q11EdgeS000G008082E2LogP3 = N3.frac (1982805033720658864945690717752197430970071451823222245388486702716129) (277192170091832191050958608458202688137970029580497192458709644087964390625) := rfl
  have hBridge3 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt4 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge8 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge10 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge9.trans hBridge8
  have hInt11 : (277192170091832191050958608458202688137970029580497192458709644087964390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1982805033720658864945690717752197430970071451823222245388486702716129 : Int) * (125629993583215244987809 : Int) * (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 : Int) = (249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361 : Int) * 277192170091832191050958608458202688137970029580497192458709644087964390625 * 6520191022887621507141025 := rfl
  have hBridge15 : (q11EdgeS000G008082E2LogP3 * (q11EdgeS000G008082E2LogY ^ 2)) = N3.frac (249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361) (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361 : Int) * 1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 = (249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361 : Int) * 1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 := rfl
  have hBridge19 : (q11EdgeS000G008082E2LogP3 * (q11EdgeS000G008082E2LogY ^ 2)) = q11EdgeS000G008082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 3 q11EdgeS000G008082E2LogP3 q11EdgeS000G008082E2LogP4 q11EdgeS000G008082E2LogP3_exact hBridge19
theorem q11EdgeS000G008082E2LogP5_exact : (q11EdgeS000G008082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082E2LogP5 := by
  have hBridge1 : q11EdgeS000G008082E2LogP5 = N3.frac (31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049) (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625) := rfl
  have hBridge2 : q11EdgeS000G008082E2LogP4 = N3.frac (249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361) (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625) := rfl
  have hBridge3 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt4 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge8 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge10 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge9.trans hBridge8
  have hInt11 : (1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249099783663093260662970015566007910412908818153515018487229984207339857367395298793792671361 : Int) * (125629993583215244987809 : Int) * (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 : Int) = (31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049 : Int) * 1807345899047502899405652506961750858030712338490126236237217446288219304136108089276404350062890625 * 6520191022887621507141025 := rfl
  have hBridge15 : (q11EdgeS000G008082E2LogP4 * (q11EdgeS000G008082E2LogY ^ 2)) = N3.frac (31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049) (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049 : Int) * 11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 = (31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049 : Int) * 11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 := rfl
  have hBridge19 : (q11EdgeS000G008082E2LogP4 * (q11EdgeS000G008082E2LogY ^ 2)) = q11EdgeS000G008082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 4 q11EdgeS000G008082E2LogP4 q11EdgeS000G008082E2LogP5 q11EdgeS000G008082E2LogP4_exact hBridge19
theorem q11EdgeS000G008082E2LogP6_exact : (q11EdgeS000G008082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082E2LogP6 := by
  have hBridge1 : q11EdgeS000G008082E2LogP6 = N3.frac (3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641) (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625) := rfl
  have hBridge2 : q11EdgeS000G008082E2LogP5 = N3.frac (31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049) (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625) := rfl
  have hBridge3 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hInt4 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge8 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge10 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge9.trans hBridge8
  have hInt11 : (11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31294404223174712050917256427533614938359211617901829804164511221458079850138894791015905743237811692414971988438049 : Int) * (125629993583215244987809 : Int) * (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 : Int) = (3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641 : Int) * 11784240506222285847061399955514289220869046622445990974088437417514901742821733795168165842406011800527352194806291025390625 * 6520191022887621507141025 := rfl
  have hBridge15 : (q11EdgeS000G008082E2LogP5 * (q11EdgeS000G008082E2LogY ^ 2)) = N3.frac (3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641) (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641 : Int) * 76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 = (3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641 : Int) * 76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 := rfl
  have hBridge19 : (q11EdgeS000G008082E2LogP5 * (q11EdgeS000G008082E2LogY ^ 2)) = q11EdgeS000G008082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2LogY ^ 2) 5 q11EdgeS000G008082E2LogP5 q11EdgeS000G008082E2LogP6 q11EdgeS000G008082E2LogP5_exact hBridge19
def q11EdgeS000G008082E2LogPositive : QI := ⟨((-247392909817 : Rat) / 137438953472), ((-989571639251 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082E2LogPositive_exact : logPos q11EdgeS000G008082E2LogArgument q11EdgeS000G008082E2LogK = q11EdgeS000G008082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082E2LogArgument q11EdgeS000G008082E2LogK q11EdgeS000G008082E2LogDown q11EdgeS000G008082E2LogUp q11EdgeS000G008082E2LogY q11EdgeS000G008082E2LogH0 q11EdgeS000G008082E2LogP6 q11EdgeS000G008082E2LogPositive
    q11EdgeS000G008082E2LogDown_exact q11EdgeS000G008082E2LogUp_exact q11EdgeS000G008082E2LogY_exact q11EdgeS000G008082E2LogH0_exact q11EdgeS000G008082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E2LogDown = N3.frac (1453954844079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082E2LogUp = N3.frac (90872177755) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G008082E2LogY = N3.frac (354443216303) (2553466471855) := rfl
  have hBridge7 : q11EdgeS000G008082E2LogH0 = N3.frac (747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092) (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375) := rfl
  have hBridge8 : q11EdgeS000G008082E2LogP6 = N3.frac (3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641) (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1453954844079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1453954844078 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2553466471855 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2553466471854 rfl
  have hInt15 : (0 : Int) * 2553466471855 ≤ (354443216303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354443216303 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G008082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354443216303 : Int) * (747231239698089268583783042497746230172649973195761875450215109847473731877203431051840381258463578494877961280989769522623092 : Int) * (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 : Int) = (264851043920668695040444875410052108451087399484132578583081539687547037285862241947041207060623593501907448407905515840837213649698668876 : Int) * 2553466471855 * 742407151892004008364868197197400220914749937214097431367571557303438809797769229095594448071578743433223188272796334599609375 := rfl
  have hBridge21 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0) = N3.frac (264851043920668695040444875410052108451087399484132578583081539687547037285862241947041207060623593501907448407905515840837213649698668876) (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (264851043920668695040444875410052108451087399484132578583081539687547037285862241947041207060623593501907448407905515840837213649698668876 : Int) * (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 : Int) = (529702087841337390080889750820104216902174798968265157166163079375094074571724483894082414121247187003814896815811031681674427299397337752 : Int) * 1 * 1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) = N3.frac (529702087841337390080889750820104216902174798968265157166163079375094074571724483894082414121247187003814896815811031681674427299397337752) (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (196196870953862809110873444960243115079150637997152718635609931892208684864870086348253369457261229385554914143585546743757679749456220927045818442130140380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354443216303 : Int) * (3931515801747983138500114853265690319469872895945290755012303821950466246551744142350588059530148080795483616542518544366459991345956744641 : Int) * (196196870953862809110873444960243115079150637997152718635609931892208684864870086348253369457261229385554914143585546743757679749456220927045818442130140380859375 : Int) = (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223 : Int) * 2553466471855 * 76835499160219228634972745830638877182246893112359815679186292118148750543689008804454854707764176712550435934177153336914214624279109018027587890625 := rfl
  have hBridge31 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) = N3.frac (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223) (196196870953862809110873444960243115079150637997152718635609931892208684864870086348253369457261229385554914143585546743757679749456220927045818442130140380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2553466471855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (354443216303 : Int) * (354443216303 : Int) * (6520191022887621507141025 : Int) = (125629993583215244987809 : Int) * 2553466471855 * 2553466471855 := rfl
  have hBridge36 : (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) = N3.frac (125629993583215244987809) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G008082E2LogY ^ 2) = (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogY) := pow_two q11EdgeS000G008082E2LogY
  have hBridge38 : (q11EdgeS000G008082E2LogY ^ 2) = N3.frac (125629993583215244987809) (6520191022887621507141025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6520191022887621507141025 - (125629993583215244987809 : Int) * 1) * (6520191022887621507141025 : Int) = (6394561029304406262153216 : Int) * 1 * 6520191022887621507141025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2)) = N3.frac (6394561029304406262153216) (6520191022887621507141025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (196196870953862809110873444960243115079150637997152718635609931892208684864870086348253369457261229385554914143585546743757679749456220927045818442130140380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6520191022887621507141025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (192416581150625626030353143038548723622018925877609633842023426568739639440470975473854706157185825372945506969714092728992354783283298423982179693363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6394561029304406262153216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223 : Int) * 6520191022887621507141025 * (192416581150625626030353143038548723622018925877609633842023426568739639440470975473854706157185825372945506969714092728992354783283298423982179693363200000000000 : Int) = (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223 : Int) * 196196870953862809110873444960243115079150637997152718635609931892208684864870086348253369457261229385554914143585546743757679749456220927045818442130140380859375 * (6394561029304406262153216 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))) = N3.frac (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223) (192416581150625626030353143038548723622018925877609633842023426568739639440470975473854706157185825372945506969714092728992354783283298423982179693363200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (192416581150625626030353143038548723622018925877609633842023426568739639440470975473854706157185825372945506969714092728992354783283298423982179693363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223 : Int) * (96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 : Int) = (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223 : Int) * 1 * 192416581150625626030353143038548723622018925877609633842023426568739639440470975473854706157185825372945506969714092728992354783283298423982179693363200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2)))) = N3.frac (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223) (96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G008082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G008082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G008082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G008082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((90872177755 : Int) * 1099511627776 - (1453954844079 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G008082E2LogUp - q11EdgeS000G008082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1453954844079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1453954844079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1453954844079 : Int) = (1 : Int) * 1099511627776 * (1453954844079 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G008082E2LogUp - q11EdgeS000G008082E2LogDown) / q11EdgeS000G008082E2LogDown) = N3.frac (1) (1453954844079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (224486011342396563702078666878306844225688746857211239482360664330196246013882804719497157183383462935103091464666441517157747247163848161312542975590400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((529702087841337390080889750820104216902174798968265157166163079375094074571724483894082414121247187003814896815811031681674427299397337752 : Int) * 96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 - (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223 : Int) * 1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625) * (224486011342396563702078666878306844225688746857211239482360664330196246013882804719497157183383462935103091464666441517157747247163848161312542975590400000000000 : Int) = (62726154219922491761961931071131288358414395765717916295368333433384474025033129526630399931973338740842882550615943366819446655021431769230362167152556137789821 : Int) * 1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 * 96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) = N3.frac (62726154219922491761961931071131288358414395765717916295368333433384474025033129526630399931973338740842882550615943366819446655021431769230362167152556137789821) (224486011342396563702078666878306844225688746857211239482360664330196246013882804719497157183383462935103091464666441517157747247163848161312542975590400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G008082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (224486011342396563702078666878306844225688746857211239482360664330196246013882804719497157183383462935103091464666441517157747247163848161312542975590400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((62726154219922491761961931071131288358414395765717916295368333433384474025033129526630399931973338740842882550615943366819446655021431769230362167152556137789821 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 224486011342396563702078666878306844225688746857211239482360664330196246013882804719497157183383462935103091464666441517157747247163848161312542975590400000000000) * (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 : Int) = (-3946087727455739777312395872997102035894954508646609566294003876039405247193608490073408254529386239889881968627468773238984491523529391585376529923969671951565877418859 : Int) * 224486011342396563702078666878306844225688746857211239482360664330196246013882804719497157183383462935103091464666441517157747247163848161312542975590400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) + ((q11EdgeS000G008082E2LogK : Rat) * L2.hi)) = N3.frac (-3946087727455739777312395872997102035894954508646609566294003876039405247193608490073408254529386239889881968627468773238984491523529391585376529923969671951565877418859) (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (134691606805437938221247200126984106535413248114326743689416398598117747608329682831698294310030077761061854878799864910294648348298308896787525785354240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((529702087841337390080889750820104216902174798968265157166163079375094074571724483894082414121247187003814896815811031681674427299397337752 : Int) * 96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 + (1393499105717622853053393015926394179832473331149453702733052184989942707178240376929082706443293316751013919803672609417269880811030454545271699082223 : Int) * 1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625) * (134691606805437938221247200126984106535413248114326743689416398598117747608329682831698294310030077761061854878799864910294648348298308896787525785354240000000000 : Int) = (37635692535855292553186502631228273459642541162961675104439470427683230532991717296077313014585434822546950817272404995541951299381214727809102573018294440104117 : Int) * 1895711770821594563224957903029739941077584102907664135842370952086859855313190199468210767841260182494246664349711667785040614842431640625 * 96208290575312813015176571519274361811009462938804816921011713284369819720235487736927353078592912686472753484857046364496177391641649211991089846681600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) = N3.frac (37635692535855292553186502631228273459642541162961675104439470427683230532991717296077313014585434822546950817272404995541951299381214727809102573018294440104117) (134691606805437938221247200126984106535413248114326743689416398598117747608329682831698294310030077761061854878799864910294648348298308896787525785354240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (134691606805437938221247200126984106535413248114326743689416398598117747608329682831698294310030077761061854878799864910294648348298308896787525785354240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1453954844079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (44897202268479312740415733375661368845137749371442247896472132866039249202776560943899431436676692587020618292933288303431549449432769632262508595118080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((37635692535855292553186502631228273459642541162961675104439470427683230532991717296077313014585434822546950817272404995541951299381214727809102573018294440104117 : Int) * 1453954844079 + (1 : Int) * 134691606805437938221247200126984106535413248114326743689416398598117747608329682831698294310030077761061854878799864910294648348298308896787525785354240000000000) * (44897202268479312740415733375661368845137749371442247896472132866039249202776560943899431436676692587020618292933288303431549449432769632262508595118080000000000 : Int) = (12545230845315976882690762727433178341540540460613183209990838979429609313522872316228079058172934311973656121562348094361006133636146979593962692916284813368039 : Int) * 134691606805437938221247200126984106535413248114326743689416398598117747608329682831698294310030077761061854878799864910294648348298308896787525785354240000000000 * 1453954844079 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) + ((q11EdgeS000G008082E2LogUp - q11EdgeS000G008082E2LogDown) / q11EdgeS000G008082E2LogDown)) = N3.frac (12545230845315976882690762727433178341540540460613183209990838979429609313522872316228079058172934311973656121562348094361006133636146979593962692916284813368039) (44897202268479312740415733375661368845137749371442247896472132866039249202776560943899431436676692587020618292933288303431549449432769632262508595118080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G008082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (44897202268479312740415733375661368845137749371442247896472132866039249202776560943899431436676692587020618292933288303431549449432769632262508595118080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12545230845315976882690762727433178341540540460613183209990838979429609313522872316228079058172934311973656121562348094361006133636146979593962692916284813368039 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 44897202268479312740415733375661368845137749371442247896472132866039249202776560943899431436676692587020618292933288303431549449432769632262508595118080000000000) * (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 : Int) = (-3946087727390726177193593718699623588234851554174120110363701847676756748550753860703285362957775095034570547448309129744932799262266672314957344971134130217832365417621 : Int) * 44897202268479312740415733375661368845137749371442247896472132866039249202776560943899431436676692587020618292933288303431549449432769632262508595118080000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) + ((q11EdgeS000G008082E2LogUp - q11EdgeS000G008082E2LogDown) / q11EdgeS000G008082E2LogDown)) + ((q11EdgeS000G008082E2LogK : Rat) * L2.lo)) = N3.frac (-3946087727390726177193593718699623588234851554174120110363701847676756748550753860703285362957775095034570547448309129744932799262266672314957344971134130217832365417621) (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1979143278536 : Int) * 2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 ≤ (-3946087727455739777312395872997102035894954508646609566294003876039405247193608490073408254529386239889881968627468773238984491523529391585376529923969671951565877418859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1332925499776116285994747655787748655449357253237163913432759616150376223131960819001077492547449800347898358184273151282485171686485298490096498733071487092659549372416 rfl
  have hInt114 : (-3946087727455739777312395872997102035894954508646609566294003876039405247193608490073408254529386239889881968627468773238984491523529391585376529923969671951565877418859 : Int) * 1099511627776 < ((-1979143278536 : Int)+1) * 2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859320704739475156408364325445716620192134415290289597137168746449196491847363445837761933071529329877717769400360066658508453774099156210221303762928512907340450627583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) + ((q11EdgeS000G008082E2LogK : Rat) * L2.hi))) = N3.frac (-1979143278536) 1099511627776 := root129_rdn_cert (-1979143278536 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1979143278502 : Int)-1) * 2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 < (-3946087727390726177193593718699623588234851554174120110363701847676756748550753860703285362957775095034570547448309129744932799262266672314957344971134130217832365417621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472010044963702341608093994120812403073833292754197672955294431692097038895258172381497197887527203004307093804001290898090265689919466731021294849186437375084256559103 rfl
  have hInt118 : (-3946087727390726177193593718699623588234851554174120110363701847676756748550753860703285362957775095034570547448309129744932799262266672314957344971134130217832365417621 : Int) * 1099511627776 ≤ (-1979143278502 : Int) * 2192246204515591442403111981233465275641491668527453510569928362599572714979324264838839425618979130225616127584633217940993625460584454700317802496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1720236159551889100795017987112652872567658375773255837614633930907475676084066092457342227731451927221309033780631927042903359770664987969296507646813562624915743440896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) + ((q11EdgeS000G008082E2LogUp - q11EdgeS000G008082E2LogDown) / q11EdgeS000G008082E2LogDown)) + ((q11EdgeS000G008082E2LogK : Rat) * L2.lo))) = N3.frac (-1979143278502) 1099511627776 := root129_rup_cert (-1979143278502 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G008082E2LogPositive.lo = N3.frac (-247392909817) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G008082E2LogPositive.hi = N3.frac (-989571639251) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1979143278536 : Int) * 137438953472 = (-247392909817 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) + ((q11EdgeS000G008082E2LogK : Rat) * L2.hi))) = q11EdgeS000G008082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1979143278502 : Int) * 549755813888 = (-989571639251 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082E2LogY * q11EdgeS000G008082E2LogP6) / ((1 : Rat) - (q11EdgeS000G008082E2LogY ^ 2))))) + ((q11EdgeS000G008082E2LogUp - q11EdgeS000G008082E2LogDown) / q11EdgeS000G008082E2LogDown)) + ((q11EdgeS000G008082E2LogK : Rat) * L2.lo))) = q11EdgeS000G008082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G008082E2LogValue : QI := ⟨((-247392909817 : Rat) / 137438953472), ((-989571639251 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082E2LogValue_exact : logI q11EdgeS000G008082E2LogArgument = q11EdgeS000G008082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082E2LogArgument q11EdgeS000G008082E2LogK q11EdgeS000G008082E2LogPositive q11EdgeS000G008082E2LogValue q11EdgeS000G008082E2LogK_exact q11EdgeS000G008082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E2LogArgument = N3.frac (4132739504054681167442354566544380748676641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (4132739504054681167442354566544380748676641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4132739504054681167442354566544380748676640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082E2LogPositive.lo = N3.frac (-247392909817) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G008082E2LogPositive.hi = N3.frac (-989571639251) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082E2LogValue.lo = N3.frac (-247392909817) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G008082E2LogValue.hi = N3.frac (-989571639251) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-247392909817 : Int) * 137438953472 = (-247392909817 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G008082E2LogPositive.lo = q11EdgeS000G008082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-989571639251 : Int) * 549755813888 = (-989571639251 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082E2LogPositive.hi = q11EdgeS000G008082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082E2AtanMagnitude : Rat := ((2031543039241425770129 : Rat) / 74648400950000000000)
def q11EdgeS000G008082E2AtanReduced : Rat := ((74648400950000000000 : Rat) / 2031543039241425770129)
def q11EdgeS000G008082E2AtanRatio : Rat := ((74648400950000000000 : Rat) / 2031543039241425770129)
def q11EdgeS000G008082E2AtanDown : Rat := ((40401204037 : Rat) / 1099511627776)
def q11EdgeS000G008082E2AtanUp : Rat := ((20200602019 : Rat) / 549755813888)
def q11EdgeS000G008082E2AtanIndex : Nat := 0
theorem q11EdgeS000G008082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082E2AtanArgument = q11EdgeS000G008082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082E2AtanArgument = N3.frac (2031543039241425770129) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (2031543039241425770129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031543039241425770129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082E2AtanMagnitude = N3.frac (2031543039241425770129) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031543039241425770129 : Int) * 74648400950000000000 = (2031543039241425770129 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082E2AtanArgument = q11EdgeS000G008082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082E2AtanMagnitude = q11EdgeS000G008082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G008082E2AtanMagnitude = N3.frac (2031543039241425770129) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (2031543039241425770129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1956894638291425770128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (2031543039241425770129 : Int) = (74648400950000000000 : Int) * 1 * (2031543039241425770129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082E2AtanMagnitude) = N3.frac (74648400950000000000) (2031543039241425770129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082E2AtanReduced = N3.frac (74648400950000000000) (2031543039241425770129) := rfl
  have hInt14 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 2031543039241425770129 = (74648400950000000000 : Int) * 2031543039241425770129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082E2AtanMagnitude) = q11EdgeS000G008082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082E2AtanIndex_exact : atIdx q11EdgeS000G008082E2AtanReduced = q11EdgeS000G008082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G008082E2AtanReduced = N3.frac (74648400950000000000) (2031543039241425770129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2031543039241425770129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031543039241425770128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 2031543039241425770129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434355831641425770128 rfl
  have hBridge13 : q11EdgeS000G008082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082E2AtanIndex]
theorem q11EdgeS000G008082E2AtanRatio_exact : (q11EdgeS000G008082E2AtanReduced - (q11EdgeS000G008082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082E2AtanReduced * ((q11EdgeS000G008082E2AtanIndex : Rat) / 4)) = q11EdgeS000G008082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G008082E2AtanReduced = N3.frac (74648400950000000000) (2031543039241425770129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 2031543039241425770129) * (2031543039241425770129 : Int) = (74648400950000000000 : Int) * 2031543039241425770129 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082E2AtanReduced - ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (2031543039241425770129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2031543039241425770129 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082E2AtanReduced * ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082E2AtanReduced * ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (2031543039241425770129 : Int) = (74648400950000000000 : Int) * 2031543039241425770129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082E2AtanReduced - ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082E2AtanReduced * ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (2031543039241425770129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082E2AtanRatio = N3.frac (74648400950000000000) (2031543039241425770129) := rfl
  have hInt35 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2031543039241425770129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 2031543039241425770129 = (74648400950000000000 : Int) * 2031543039241425770129 := rfl
  have hBridge38 : ((q11EdgeS000G008082E2AtanReduced - ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082E2AtanReduced * ((q11EdgeS000G008082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082E2AtanDown_exact : rdn q11EdgeS000G008082E2AtanRatio = q11EdgeS000G008082E2AtanDown := by
  have hBridge1 : q11EdgeS000G008082E2AtanRatio = N3.frac (74648400950000000000) (2031543039241425770129) := rfl
  have hInt2 : 0 < (2031543039241425770129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40401204037 : Int) * 2031543039241425770129 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070064545428411189227 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((40401204037 : Int)+1) * 2031543039241425770129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961478493813014580901 rfl
  have hBridge5 : (rdn q11EdgeS000G008082E2AtanRatio) = N3.frac (40401204037) 1099511627776 := root129_rdn_cert (40401204037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40401204037 : Int) * 1099511627776 = (40401204037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082E2AtanRatio) = q11EdgeS000G008082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082E2AtanUp_exact : rup q11EdgeS000G008082E2AtanRatio = q11EdgeS000G008082E2AtanUp := by
  have hBridge1 : q11EdgeS000G008082E2AtanRatio = N3.frac (74648400950000000000) (2031543039241425770129) := rfl
  have hInt2 : 0 < (2031543039241425770129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40401204038 : Int)-1) * 2031543039241425770129 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070064545428411189226 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (40401204038 : Int) * 2031543039241425770129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 961478493813014580902 rfl
  have hBridge5 : (rup q11EdgeS000G008082E2AtanRatio) = N3.frac (40401204038) 1099511627776 := root129_rup_cert (40401204038 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082E2AtanUp = N3.frac (20200602019) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40401204038 : Int) * 549755813888 = (20200602019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082E2AtanRatio) = q11EdgeS000G008082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082E2AtanH0 : Rat := ((8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G008082E2AtanH1 : Rat := ((2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G008082E2AtanH2 : Rat := ((1223245408951321185900713643657505393556162168039906904746813145791065884013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G008082E2AtanH3 : Rat := ((144536887539977471174339055885771249468198562128079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G008082E2AtanH4 : Rat := ((13283493700172167175891615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082E2AtanP1 : Rat := ((1632257287639305097369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082E2AtanP2 : Rat := ((2664263853051621177002300563327986570722161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082E2AtanP3 : Rat := ((4348764090337483315317395694603069196274790149915462542751094409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082E2AtanP4 : Rat := ((7098301878677470480875753323347686851862476016926035458252769764327369119277056509921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082E2AtanP5 : Rat := ((11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082E2AtanP6 : Rat := ((18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082E2AtanH6_exact : hsum (-q11EdgeS000G008082E2AtanDown ^ 2) 6 0 = q11EdgeS000G008082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge8 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (-1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082E2AtanH5_exact : hsum (-q11EdgeS000G008082E2AtanDown ^ 2) 5 1 = q11EdgeS000G008082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge8 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (-1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1632257287639305097369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH6)) = q11EdgeS000G008082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E2AtanDown ^ 2) 5 0 q11EdgeS000G008082E2AtanH6 q11EdgeS000G008082E2AtanH5 q11EdgeS000G008082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25023787e6acef2f : q11EdgeS000G008082E2AtanH4 = N3.frac (13283493700172167175891615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanH4_exact : hsum (-q11EdgeS000G008082E2AtanDown ^ 2) 4 2 = q11EdgeS000G008082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge8 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (-1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E2AtanH4 = N3.frac (13283493700172167175891615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25023787e6acef2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1632257287639305097369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1632257287639305097369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH5) = N3.frac (-1632257287639305097369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1632257287639305097369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283493700172167175891615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH5)) = N3.frac (13283493700172167175891615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283493700172167175891615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283493700172167175891615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH5)) = q11EdgeS000G008082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E2AtanDown ^ 2) 4 1 q11EdgeS000G008082E2AtanH5 q11EdgeS000G008082E2AtanH4 q11EdgeS000G008082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_97d1610556a8b8e3 : q11EdgeS000G008082E2AtanH3 = N3.frac (144536887539977471174339055885771249468198562128079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanH3_exact : hsum (-q11EdgeS000G008082E2AtanDown ^ 2) 3 3 = q11EdgeS000G008082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge8 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (-1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E2AtanH3 = N3.frac (144536887539977471174339055885771249468198562128079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97d1610556a8b8e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E2AtanH4 = N3.frac (13283493700172167175891615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25023787e6acef2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1632257287639305097369 : Int) * (13283493700172167175891615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21682079397416818260820364734395639676965660935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH4) = N3.frac (-21682079397416818260820364734395639676965660935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21682079397416818260820364734395639676965660935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144536887539977471174339055885771249468198562128079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH4)) = N3.frac (144536887539977471174339055885771249468198562128079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144536887539977471174339055885771249468198562128079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144536887539977471174339055885771249468198562128079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH4)) = q11EdgeS000G008082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E2AtanDown ^ 2) 3 2 q11EdgeS000G008082E2AtanH4 q11EdgeS000G008082E2AtanH3 q11EdgeS000G008082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9073b39cdade2ee6 : q11EdgeS000G008082E2AtanH2 = N3.frac (1223245408951321185900713643657505393556162168039906904746813145791065884013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanH2_exact : hsum (-q11EdgeS000G008082E2AtanDown ^ 2) 2 4 = q11EdgeS000G008082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge8 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (-1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E2AtanH2 = N3.frac (1223245408951321185900713643657505393556162168039906904746813145791065884013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9073b39cdade2ee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E2AtanH3 = N3.frac (144536887539977471174339055885771249468198562128079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97d1610556a8b8e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1632257287639305097369 : Int) * (144536887539977471174339055885771249468198562128079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-235921388019830900102304871467427582456834498979406646291990340943924151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH3) = N3.frac (-235921388019830900102304871467427582456834498979406646291990340943924151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-235921388019830900102304871467427582456834498979406646291990340943924151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223245408951321185900713643657505393556162168039906904746813145791065884013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH3)) = N3.frac (1223245408951321185900713643657505393556162168039906904746813145791065884013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223245408951321185900713643657505393556162168039906904746813145791065884013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223245408951321185900713643657505393556162168039906904746813145791065884013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH3)) = q11EdgeS000G008082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E2AtanDown ^ 2) 2 3 q11EdgeS000G008082E2AtanH3 q11EdgeS000G008082E2AtanH2 q11EdgeS000G008082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d47bddb5280e17d6 : q11EdgeS000G008082E2AtanH1 = N3.frac (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanH1_exact : hsum (-q11EdgeS000G008082E2AtanDown ^ 2) 1 5 = q11EdgeS000G008082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge8 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (-1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E2AtanH1 = N3.frac (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d47bddb5280e17d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E2AtanH2 = N3.frac (1223245408951321185900713643657505393556162168039906904746813145791065884013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9073b39cdade2ee6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1632257287639305097369 : Int) * (1223245408951321185900713643657505393556162168039906904746813145791065884013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1996651233332116059239728118293732796798896797451921472083307470861717455139722620240225025461797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH2) = N3.frac (-1996651233332116059239728118293732796798896797451921472083307470861717455139722620240225025461797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1996651233332116059239728118293732796798896797451921472083307470861717455139722620240225025461797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH2)) = N3.frac (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH2)) = q11EdgeS000G008082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E2AtanDown ^ 2) 1 4 q11EdgeS000G008082E2AtanH2 q11EdgeS000G008082E2AtanH1 q11EdgeS000G008082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc5915a485dc8181 : q11EdgeS000G008082E2AtanH0 = N3.frac (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanH0_exact : hsum (-q11EdgeS000G008082E2AtanDown ^ 2) 0 6 = q11EdgeS000G008082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge8 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (-1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E2AtanH0 = N3.frac (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc5915a485dc8181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E2AtanH1 = N3.frac (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d47bddb5280e17d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1632257287639305097369 : Int) * (2465068375255319029107010342507538959569324826524482027816749749563802065821500112656280985386283483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4023625820039675748433527096480712111330701063928624836331249496036618758496790045122393041211669909566291849176351456227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH1) = N3.frac (-4023625820039675748433527096480712111330701063928624836331249496036618758496790045122393041211669909566291849176351456227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4023625820039675748433527096480712111330701063928624836331249496036618758496790045122393041211669909566291849176351456227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH1)) = N3.frac (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082E2AtanDown ^ 2)) * q11EdgeS000G008082E2AtanH1)) = q11EdgeS000G008082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E2AtanDown ^ 2) 0 5 q11EdgeS000G008082E2AtanH1 q11EdgeS000G008082E2AtanH0 q11EdgeS000G008082E2AtanH1_exact hBridge33
theorem q11EdgeS000G008082E2AtanP0_exact : (q11EdgeS000G008082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dbd6b73536032577 : q11EdgeS000G008082E2AtanP1 = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanP1_exact : (q11EdgeS000G008082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G008082E2AtanP1 = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbd6b73536032577
  have hBridge2 : q11EdgeS000G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge10 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1632257287639305097369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E2AtanP0 * (q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1632257287639305097369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1632257287639305097369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E2AtanP0 * (q11EdgeS000G008082E2AtanDown ^ 2)) = q11EdgeS000G008082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2AtanDown ^ 2) 0 q11EdgeS000G008082E2AtanP0 q11EdgeS000G008082E2AtanP1 q11EdgeS000G008082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4bb5f1d5aba808e7 : q11EdgeS000G008082E2AtanP2 = N3.frac (2664263853051621177002300563327986570722161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanP2_exact : (q11EdgeS000G008082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G008082E2AtanP2 = N3.frac (2664263853051621177002300563327986570722161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bb5f1d5aba808e7
  have hBridge2 : q11EdgeS000G008082E2AtanP1 = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbd6b73536032577
  have hBridge3 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge10 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1632257287639305097369 : Int) * (1632257287639305097369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2664263853051621177002300563327986570722161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E2AtanP1 * (q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (2664263853051621177002300563327986570722161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2664263853051621177002300563327986570722161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2664263853051621177002300563327986570722161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E2AtanP1 * (q11EdgeS000G008082E2AtanDown ^ 2)) = q11EdgeS000G008082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2AtanDown ^ 2) 1 q11EdgeS000G008082E2AtanP1 q11EdgeS000G008082E2AtanP2 q11EdgeS000G008082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_34890f297f2fcc7f : q11EdgeS000G008082E2AtanP3 = N3.frac (4348764090337483315317395694603069196274790149915462542751094409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanP3_exact : (q11EdgeS000G008082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G008082E2AtanP3 = N3.frac (4348764090337483315317395694603069196274790149915462542751094409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34890f297f2fcc7f
  have hBridge2 : q11EdgeS000G008082E2AtanP2 = N3.frac (2664263853051621177002300563327986570722161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bb5f1d5aba808e7
  have hBridge3 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge10 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2664263853051621177002300563327986570722161 : Int) * (1632257287639305097369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4348764090337483315317395694603069196274790149915462542751094409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E2AtanP2 * (q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (4348764090337483315317395694603069196274790149915462542751094409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4348764090337483315317395694603069196274790149915462542751094409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4348764090337483315317395694603069196274790149915462542751094409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E2AtanP2 * (q11EdgeS000G008082E2AtanDown ^ 2)) = q11EdgeS000G008082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2AtanDown ^ 2) 2 q11EdgeS000G008082E2AtanP2 q11EdgeS000G008082E2AtanP3 q11EdgeS000G008082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36aa58179302868e : q11EdgeS000G008082E2AtanP4 = N3.frac (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanP4_exact : (q11EdgeS000G008082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G008082E2AtanP4 = N3.frac (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36aa58179302868e
  have hBridge2 : q11EdgeS000G008082E2AtanP3 = N3.frac (4348764090337483315317395694603069196274790149915462542751094409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34890f297f2fcc7f
  have hBridge3 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge10 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4348764090337483315317395694603069196274790149915462542751094409 : Int) * (1632257287639305097369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E2AtanP3 * (q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E2AtanP3 * (q11EdgeS000G008082E2AtanDown ^ 2)) = q11EdgeS000G008082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2AtanDown ^ 2) 3 q11EdgeS000G008082E2AtanP3 q11EdgeS000G008082E2AtanP4 q11EdgeS000G008082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ef0604eb77a4740d : q11EdgeS000G008082E2AtanP5 = N3.frac (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanP5_exact : (q11EdgeS000G008082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G008082E2AtanP5 = N3.frac (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef0604eb77a4740d
  have hBridge2 : q11EdgeS000G008082E2AtanP4 = N3.frac (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36aa58179302868e
  have hBridge3 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge10 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7098301878677470480875753323347686851862476016926035458252769764327369119277056509921 : Int) * (1632257287639305097369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E2AtanP4 * (q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E2AtanP4 * (q11EdgeS000G008082E2AtanDown ^ 2)) = q11EdgeS000G008082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2AtanDown ^ 2) 4 q11EdgeS000G008082E2AtanP4 q11EdgeS000G008082E2AtanP5 q11EdgeS000G008082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_defb23c4d9caee93 : q11EdgeS000G008082E2AtanP6 = N3.frac (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanP6_exact : (q11EdgeS000G008082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G008082E2AtanP6 = N3.frac (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_defb23c4d9caee93
  have hBridge2 : q11EdgeS000G008082E2AtanP5 = N3.frac (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef0604eb77a4740d
  have hBridge3 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40401204037 : Int) * (40401204037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1632257287639305097369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E2AtanDown ^ 2) = (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanDown) := pow_two q11EdgeS000G008082E2AtanDown
  have hBridge10 : (q11EdgeS000G008082E2AtanDown ^ 2) = N3.frac (1632257287639305097369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11586254971335071688839298394371625829320634284361118025751794126466054407275995557820362431289760219497849 : Int) * (1632257287639305097369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E2AtanP5 * (q11EdgeS000G008082E2AtanDown ^ 2)) = N3.frac (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E2AtanP5 * (q11EdgeS000G008082E2AtanDown ^ 2)) = q11EdgeS000G008082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E2AtanDown ^ 2) 5 q11EdgeS000G008082E2AtanP5 q11EdgeS000G008082E2AtanP6 q11EdgeS000G008082E2AtanP5_exact hBridge19
def q11EdgeS000G008082E2AtanSeries : QI := ⟨((5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Rat) / (45045 * 2 ^ 520)), ((5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082E2AtanShifted : QI := ⟨((5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Rat) / (45045 * 2 ^ 520)), ((5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082E2AtanPositive : QI := ⟨((4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G008082E2AtanValue : QI := ⟨((1686725790277 : Rat) / 1099511627776), ((1686725790279 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_826ae9cfe0d8a2de : q11EdgeS000G008082E2AtanSeries.lo = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c11c610198b4e14 : q11EdgeS000G008082E2AtanSeries.hi = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanSeries_exact : atser q11EdgeS000G008082E2AtanRatio = q11EdgeS000G008082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082E2AtanRatio q11EdgeS000G008082E2AtanDown q11EdgeS000G008082E2AtanUp q11EdgeS000G008082E2AtanH0 q11EdgeS000G008082E2AtanP6 q11EdgeS000G008082E2AtanSeries
    q11EdgeS000G008082E2AtanDown_exact q11EdgeS000G008082E2AtanUp_exact q11EdgeS000G008082E2AtanH0_exact q11EdgeS000G008082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E2AtanDown = N3.frac (40401204037) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082E2AtanUp = N3.frac (20200602019) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082E2AtanH0 = N3.frac (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc5915a485dc8181
  have hBridge7 : q11EdgeS000G008082E2AtanP6 = N3.frac (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_defb23c4d9caee93
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40401204037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40401204037 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40401204037 : Int) * (8943472201751098587409326403893955432441099871089330847121903420917307391529857949346598756074465916015838199036393713091613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (361327045222183762718826675280451164737037444876574453008370074320288429629846036589178347176134890638757985202847959191278294886441681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanH0) = N3.frac (361327045222183762718826675280451164737037444876574453008370074320288429629846036589178347176134890638757985202847959191278294886441681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40401204037 : Int) * (18911749113408798745366769686138488976553421182495128513284743809658968657861532782148748337602506200304653240454398167231059281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (764057434627382730702632470489267543780610078224383499823753399733304684133251830025155852871643412401065887128131362948340873335323517397 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanP6) = N3.frac (764057434627382730702632470489267543780610078224383499823753399733304684133251830025155852871643412401065887128131362948340873335323517397) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (764057434627382730702632470489267543780610078224383499823753399733304684133251830025155852871643412401065887128131362948340873335323517397 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (764057434627382730702632470489267543780610078224383499823753399733304684133251830025155852871643412401065887128131362948340873335323517397 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanP6) / (13 : Rat)) = N3.frac (764057434627382730702632470489267543780610078224383499823753399733304684133251830025155852871643412401065887128131362948340873335323517397) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((361327045222183762718826675280451164737037444876574453008370074320288429629846036589178347176134890638757985202847959191278294886441681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (764057434627382730702632470489267543780610078224383499823753399733304684133251830025155852871643412401065887128131362948340873335323517397 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanH0) - ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanP6) / (13 : Rat))) = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((361327045222183762718826675280451164737037444876574453008370074320288429629846036589178347176134890638757985202847959191278294886441681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (764057434627382730702632470489267543780610078224383499823753399733304684133251830025155852871643412401065887128131362948340873335323517397 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5678628725824088919572243898263713957615332206741998395520605753210731094588287905361688094059861374769716300391448486258025166162727256859152532811977336564733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanH0) + ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanP6) / (13 : Rat))) = N3.frac (5678628725824088919572243898263713957615332206741998395520605753210731094588287905361688094059861374769716300391448486258025166162727256859152532811977336564733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20200602019 : Int) * 1099511627776 - (40401204037 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082E2AtanUp - q11EdgeS000G008082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5678628725824088919572243898263713957615332206741998395520605753210731094588287905361688094059861374769716300391448486258025166162727256859152532811977336564733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanH0) + ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G008082E2AtanUp - q11EdgeS000G008082E2AtanDown)) = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082E2AtanSeries.lo = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_826ae9cfe0d8a2de
  have hBridge52 : q11EdgeS000G008082E2AtanSeries.hi = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c11c610198b4e14
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanH0) - ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanP6) / (13 : Rat))) = q11EdgeS000G008082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanH0) + ((q11EdgeS000G008082E2AtanDown * q11EdgeS000G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G008082E2AtanUp - q11EdgeS000G008082E2AtanDown)) = q11EdgeS000G008082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11e59b6dbfd2306b : q11EdgeS000G008082E2AtanShifted.lo = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14bea4a7d6c0e912 : q11EdgeS000G008082E2AtanShifted.hi = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanShifted_exact : atanS q11EdgeS000G008082E2AtanReduced = q11EdgeS000G008082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082E2AtanReduced q11EdgeS000G008082E2AtanRatio q11EdgeS000G008082E2AtanIndex q11EdgeS000G008082E2AtanSeries q11EdgeS000G008082E2AtanShifted
    q11EdgeS000G008082E2AtanIndex_exact q11EdgeS000G008082E2AtanRatio_exact q11EdgeS000G008082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E2AtanSeries.lo = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_826ae9cfe0d8a2de
  have hBridge5 : q11EdgeS000G008082E2AtanSeries.hi = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c11c610198b4e14
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082E2AtanSeries.lo) = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082E2AtanSeries.hi) = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082E2AtanShifted.lo = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e59b6dbfd2306b
  have hBridge17 : q11EdgeS000G008082E2AtanShifted.hi = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14bea4a7d6c0e912
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082E2AtanSeries.lo) = q11EdgeS000G008082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082E2AtanSeries.hi) = q11EdgeS000G008082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e94b5f4c7a75225f : q11EdgeS000G008082E2AtanPositive.lo = N3.frac (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7166bcb6bfd2f2df : q11EdgeS000G008082E2AtanPositive.hi = N3.frac (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E2AtanPositive_exact : atanP q11EdgeS000G008082E2AtanMagnitude = q11EdgeS000G008082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082E2AtanMagnitude q11EdgeS000G008082E2AtanReduced q11EdgeS000G008082E2AtanShifted q11EdgeS000G008082E2AtanPositive
    q11EdgeS000G008082E2AtanReduced_exact q11EdgeS000G008082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E2AtanMagnitude = N3.frac (2031543039241425770129) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (2031543039241425770129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1956894638291425770128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082E2AtanShifted.lo = N3.frac (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e59b6dbfd2306b
  have hBridge24 : q11EdgeS000G008082E2AtanShifted.hi = N3.frac (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14bea4a7d6c0e912
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5678628725964708083021227768326298004831365382984443998856949378701181819834612775336824436418180563182211296232342890370388927491052710923626073623599177542653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082E2AtanShifted.hi) = N3.frac (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5678628725824088914277325876295951633846089186251374317120977911115753440809676845209886633016426192695386239990959638318638568364776911627150280598185361003523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082E2AtanShifted.lo) = N3.frac (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082E2AtanPositive.lo = N3.frac (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e94b5f4c7a75225f
  have hBridge46 : q11EdgeS000G008082E2AtanPositive.hi = N3.frac (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7166bcb6bfd2f2df
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082E2AtanShifted.hi) = q11EdgeS000G008082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082E2AtanShifted.lo) = q11EdgeS000G008082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082E2AtanValue_exact : atanI q11EdgeS000G008082E2AtanArgument = q11EdgeS000G008082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082E2AtanArgument q11EdgeS000G008082E2AtanMagnitude q11EdgeS000G008082E2AtanPositive q11EdgeS000G008082E2AtanValue
    q11EdgeS000G008082E2AtanMagnitude_exact q11EdgeS000G008082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E2AtanArgument = N3.frac (2031543039241425770129) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (2031543039241425770129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031543039241425770129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082E2AtanPositive.lo = N3.frac (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e94b5f4c7a75225f
  have hBridge10 : q11EdgeS000G008082E2AtanPositive.hi = N3.frac (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7166bcb6bfd2f2df
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686725790277 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1662643108035570157285625326448618270404109848147326884786857461951716819965910403126548192344841499372759597326603887134488560886971941690230733023381960640112748749737951232 rfl
  have hInt13 : (4523963348324913639171831660289756441476841049957855114455803738232221226326545036802680806460101894980291845297678092439129184166106943241355254639413495238482197416888186807 : Int) * 1099511627776 < ((1686725790277 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1286354490618064053409257271423365805827862971132870184058639731566090117215060903367789833831565555804474216403914980837715265535216208911512937481886877759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G008082E2AtanPositive.lo) = N3.frac (1686725790277) 1099511627776 := root129_rdn_cert (1686725790277 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686725790279 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1662643235290335103358854739717830225780846747409530703351310006764817021624635685135943671401990864106800574489863704145116082592805121594392682704119785145878453218101428223 rfl
  have hInt17 : (4523963348327595736979085763350131743934911337671280237201617599131627971463576018752000069634962332614883459139218835372862764564530117859545661303289683651920488828496562249 : Int) * 1099511627776 ≤ (1686725790279 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1286354363363299107336027858154153850451126071870666365494187186752989915556335621358394354774416191070433239240655163827087743829383029007350987801149053254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G008082E2AtanPositive.hi) = N3.frac (1686725790279) 1099511627776 := root129_rup_cert (1686725790279 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082E2AtanValue.lo = N3.frac (1686725790277) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G008082E2AtanValue.hi = N3.frac (1686725790279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686725790277 : Int) * 1099511627776 = (1686725790277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082E2AtanPositive.lo) = q11EdgeS000G008082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686725790279 : Int) * 1099511627776 = (1686725790279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082E2AtanPositive.hi) = q11EdgeS000G008082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082E2 : EV := ⟨⟨((-51474701949 : Rat) / 68719476736), ((-102949403897 : Rat) / 137438953472)⟩, ⟨((-247392909817 : Rat) / 274877906944), ((-989571639251 : Rat) / 1099511627776)⟩, ⟨((1686725790277 : Rat) / 1099511627776), ((1686725790279 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G008082E2AtU_exact : edge q11EdgeS000G008082E2U q11EdgeS000G008082Y = q11EdgeS000G008082E2 := by
  refine q11Edge082_exact q11EdgeS000G008082E2U q11EdgeS000G008082Y q11EdgeS000G008082E2LogArgument q11EdgeS000G008082E2AtanArgument q11EdgeS000G008082E2LogValue q11EdgeS000G008082E2AtanValue q11EdgeS000G008082E2
    q11EdgeS000G008082E2LogArgument_exact q11EdgeS000G008082E2AtanArgument_exact q11EdgeS000G008082E2LogValue_exact q11EdgeS000G008082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E2U = N3.frac (2031543039241425770129) (5000212520118395605000) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (5000212520118395605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000212520118395604999 rfl
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (2031543039241425770129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031543039241425770129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082E2LogValue.lo = N3.frac (-247392909817) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G008082E2LogValue.hi = N3.frac (-989571639251) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-247392909817 : Int) * (274877906944 : Int) = (-247392909817 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.lo) = N3.frac (-247392909817) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-989571639251 : Int) * (1099511627776 : Int) = (-989571639251 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.hi) = N3.frac (-989571639251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082E2AtanValue.lo = N3.frac (1686725790277) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G008082E2AtanValue.hi = N3.frac (1686725790279) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-247392909817 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-522270816761 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.lo) - (1 : Rat)) = N3.frac (-522270816761) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2031543039241425770129 : Int) * (-522270816761 : Int) * (1374447951805328074973768581120000 : Int) = (-1061015642389743710831426266332169 : Int) * 5000212520118395605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1061015642389743710831426266332169) (1374447951805328074973768581120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (1686725790277 : Int) * (8590299698783300468586053632 : Int) = (196736536070786105567421875 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.lo) = N3.frac (196736536070786105567421875) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1061015642389743710831426266332169 : Int) * 8590299698783300468586053632 + (196736536070786105567421875 : Int) * 1374447951805328074973768581120000) * (1374447951805328074973768581120000 : Int) = (-1029537796618417933940638766332169 : Int) * 1374447951805328074973768581120000 * 8590299698783300468586053632 := rfl
  have hBridge57 : ((q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.lo)) = N3.frac (-1029537796618417933940638766332169) (1374447951805328074973768581120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-989571639251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2089083267027 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2089083267027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2031543039241425770129 : Int) * (-2089083267027 : Int) * (5497791807221312299895074324480000 : Int) = (-4244062569524438611658600827236483 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4244062569524438611658600827236483) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (1686725790279 : Int) * (8590299698783300468586053632 : Int) = (196736536071019381820390625 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.hi) = N3.frac (196736536071019381820390625) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4244062569524438611658600827236483 : Int) * 8590299698783300468586053632 + (196736536071019381820390625 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (-4118151186438986207293550827236483 : Int) * 5497791807221312299895074324480000 * 8590299698783300468586053632 := rfl
  have hBridge77 : ((q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.hi)) = N3.frac (-4118151186438986207293550827236483) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374447951805328074973768581120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-823595231184 : Int) * 1374447951805328074973768581120000 ≤ (-1029537796618417933940638766332169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651335182044051176150415343353856 rfl
  have hInt80 : (-1029537796618417933940638766332169 : Int) * 1099511627776 < ((-823595231184 : Int)+1) * 1374447951805328074973768581120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723112769761276898823353237766143 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.lo))) = N3.frac (-823595231184) 1099511627776 := root129_rdn_cert (-823595231184 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-823595231176 : Int)-1) * 5497791807221312299895074324480000 < (-4118151186438986207293550827236483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2257939944852657591925931289608191 rfl
  have hInt84 : (-4118151186438986207293550827236483 : Int) * 1099511627776 ≤ (-823595231176 : Int) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3239851862368654707969143034871808 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.hi))) = N3.frac (-823595231176) 1099511627776 := root129_rup_cert (-823595231176 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082E2.g.lo = N3.frac (-51474701949) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-823595231184 : Int) * 68719476736 = (-51474701949 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.lo))) = q11EdgeS000G008082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082E2.g.hi = N3.frac (-102949403897) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-823595231176 : Int) * 137438953472 = (-102949403897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E2AtanValue.hi))) = q11EdgeS000G008082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082E2.l.lo = N3.frac (-247392909817) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-247392909817 : Int) * 274877906944 = (-247392909817 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.lo) = q11EdgeS000G008082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082E2.l.hi = N3.frac (-989571639251) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-989571639251 : Int) * 1099511627776 = (-989571639251 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E2LogValue.hi) = q11EdgeS000G008082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082E2.a.lo = N3.frac (1686725790277) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686725790277 : Int) * 1099511627776 = (1686725790277 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G008082E2AtanValue.lo = q11EdgeS000G008082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082E2.a.hi = N3.frac (1686725790279) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686725790279 : Int) * 1099511627776 = (1686725790279 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G008082E2AtanValue.hi = q11EdgeS000G008082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082E2_exact : edge (q11EdgeS000G008082X - 2) q11EdgeS000G008082Y = q11EdgeS000G008082E2 := by
  rw [q11EdgeS000G008082E2U_exact]
  exact q11EdgeS000G008082E2AtU_exact

end Li2Lean.P0.Q11Data
end
