/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G038.Coordinates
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
def q11EdgeS004G038082F00U : Rat := ((610103592168811695981 : Rat) / 282400206314498845000)
def q11EdgeS004G038082F00LogArgument : Rat := ((458649377564060386820637516203981571552361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082F00AtanArgument : Rat := ((610103592168811695981 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082F00U_exact : q11EdgeS004G038082X + frequencyEdge 0 = q11EdgeS004G038082F00U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 2 + (1 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (610103592168811695981 : Int) * 282400206314498845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G038082X + frequencyEdge 0) = N3.frac (610103592168811695981) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082F00U = N3.frac (610103592168811695981) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (610103592168811695981 : Int) * 282400206314498845000 = (610103592168811695981 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X + frequencyEdge 0) = q11EdgeS004G038082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082F00LogArgument_exact : q11EdgeS004G038082F00U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082F00LogArgument := by
  have hBridge1 : q11EdgeS004G038082F00U = N3.frac (610103592168811695981) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (610103592168811695981 : Int) * (610103592168811695981 : Int) * (79749876526471513328433663506334025000000 : Int) = (372226393177287708207737516203981571552361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082F00U * q11EdgeS004G038082F00U) = N3.frac (372226393177287708207737516203981571552361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00U ^ 2) = (q11EdgeS004G038082F00U * q11EdgeS004G038082F00U) := pow_two q11EdgeS004G038082F00U
  have hBridge8 : (q11EdgeS004G038082F00U ^ 2) = N3.frac (372226393177287708207737516203981571552361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((372226393177287708207737516203981571552361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (458649377564060386820637516203981571552361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082F00U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (458649377564060386820637516203981571552361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082F00LogArgument = N3.frac (458649377564060386820637516203981571552361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (458649377564060386820637516203981571552361 : Int) * 79749876526471513328433663506334025000000 = (458649377564060386820637516203981571552361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082F00U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082F00AtanArgument_exact : q11EdgeS004G038082F00U / q11EdgeS004G038082Y = q11EdgeS004G038082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G038082F00U = N3.frac (610103592168811695981) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (610103592168811695981 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (610103592168811695981 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082F00U / q11EdgeS004G038082Y) = N3.frac (610103592168811695981) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082F00AtanArgument = N3.frac (610103592168811695981) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (610103592168811695981 : Int) * 293977863770000000000 = (610103592168811695981 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082F00U / q11EdgeS004G038082Y) = q11EdgeS004G038082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082F00LogK : Int := 3
def q11EdgeS004G038082F00LogDown : Rat := ((395212464323 : Rat) / 549755813888)
def q11EdgeS004G038082F00LogUp : Rat := ((790424928647 : Rat) / 1099511627776)
def q11EdgeS004G038082F00LogY : Rat := ((-154543349565 : Rat) / 944968278211)
theorem q11EdgeS004G038082F00LogK_exact : logRed q11EdgeS004G038082F00LogArgument = q11EdgeS004G038082F00LogK := by
  have hBridge1 : q11EdgeS004G038082F00LogArgument = N3.frac (458649377564060386820637516203981571552361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3429915125195533091081042537256381678759 : Int) * 458649377564060386820637516203981571552361 + (19725778970282371368454544329082476127794 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082F00LogArgument.num = (458649377564060386820637516203981571552361 : Int) ∧ q11EdgeS004G038082F00LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (-3429915125195533091081042537256381678759) (19725778970282371368454544329082476127794) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 458649377564060386820637516203981571552361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (458649377564060386820637516203981571552361 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 458649377564060386820637516203981571552361 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (637999012211772106627469308050672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (458649377564060386820637516203981571552361 : Int) * 1 * (637999012211772106627469308050672200000000 : Int) = (458649377564060386820637516203981571552361 : Int) * 79749876526471513328433663506334025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082F00LogArgument / pow2z (3 : Int)) = N3.frac (458649377564060386820637516203981571552361) (637999012211772106627469308050672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (637999012211772106627469308050672200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637999012211772106627469308050672199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (458649377564060386820637516203981571552361 : Int) * 3 ≤ (4 : Int) * 637999012211772106627469308050672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176047916154907266047964683590744085342917 rfl
  have hBridge42 : (q11EdgeS004G038082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (637999012211772106627469308050672200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637999012211772106627469308050672199999999 rfl
  have hInt45 : (2 : Int) * 637999012211772106627469308050672200000000 ≤ (458649377564060386820637516203981571552361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99950108268636947206973932510600314657083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G038082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 458649377564060386820637516203981571552361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G038082F00LogDown_exact : rdn (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK) = q11EdgeS004G038082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogArgument = N3.frac (458649377564060386820637516203981571552361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (637999012211772106627469308050672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458649377564060386820637516203981571552361 : Int) * 1 * (637999012211772106627469308050672200000000 : Int) = (458649377564060386820637516203981571552361 : Int) * 79749876526471513328433663506334025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK) = N3.frac (458649377564060386820637516203981571552361) (637999012211772106627469308050672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (637999012211772106627469308050672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790424928646 : Int) * 637999012211772106627469308050672200000000 ≤ (458649377564060386820637516203981571552361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200799606888841271985787152507217125979136 rfl
  have hInt18 : (458649377564060386820637516203981571552361 : Int) * 1099511627776 < ((790424928646 : Int)+1) * 637999012211772106627469308050672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437199405322930834641682155543455074020863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK)) = N3.frac (790424928646) 1099511627776 := root129_rdn_cert (790424928646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F00LogDown = N3.frac (395212464323) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790424928646 : Int) * 549755813888 = (395212464323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK)) = q11EdgeS004G038082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F00LogUp_exact : rup (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK) = q11EdgeS004G038082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogArgument = N3.frac (458649377564060386820637516203981571552361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (637999012211772106627469308050672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458649377564060386820637516203981571552361 : Int) * 1 * (637999012211772106627469308050672200000000 : Int) = (458649377564060386820637516203981571552361 : Int) * 79749876526471513328433663506334025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK) = N3.frac (458649377564060386820637516203981571552361) (637999012211772106627469308050672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (637999012211772106627469308050672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790424928647 : Int)-1) * 637999012211772106627469308050672200000000 < (458649377564060386820637516203981571552361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200799606888841271985787152507217125979135 rfl
  have hInt18 : (458649377564060386820637516203981571552361 : Int) * 1099511627776 ≤ (790424928647 : Int) * 637999012211772106627469308050672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437199405322930834641682155543455074020864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK)) = N3.frac (790424928647) 1099511627776 := root129_rup_cert (790424928647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F00LogUp = N3.frac (790424928647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790424928647 : Int) * 1099511627776 = (790424928647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082F00LogArgument / pow2z q11EdgeS004G038082F00LogK)) = q11EdgeS004G038082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F00LogY_exact : logCoordinate q11EdgeS004G038082F00LogDown = q11EdgeS004G038082F00LogY := by
  have hBridge1 : q11EdgeS004G038082F00LogDown = N3.frac (395212464323) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((395212464323 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154543349565 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082F00LogDown - (1 : Rat)) = N3.frac (-154543349565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((395212464323 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (944968278211 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082F00LogDown + (1 : Rat)) = N3.frac (944968278211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-154543349565 : Int) * 549755813888 * (944968278211 : Int) = (-154543349565 : Int) * 549755813888 * (944968278211 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082F00LogDown - (1 : Rat)) / (q11EdgeS004G038082F00LogDown + (1 : Rat))) = N3.frac (-154543349565) (944968278211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082F00LogDown = ((q11EdgeS004G038082F00LogDown - (1 : Rat)) / (q11EdgeS004G038082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082F00LogDown = N3.frac (-154543349565) (944968278211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt23 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-154543349565 : Int) * 944968278211 = (-154543349565 : Int) * 944968278211 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082F00LogDown = q11EdgeS004G038082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082F00LogH0 : Rat := ((4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732 : Rat) / 3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207)
def q11EdgeS004G038082F00LogH1 : Rat := ((4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687 : Rat) / 13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101)
def q11EdgeS004G038082F00LogH2 : Rat := ((5081515121020485060035947710120616774592836973128996301490699743329233952 : Rat) / 24921341905241369766435095745044239481396220706489480137666452509004526635)
def q11EdgeS004G038082F00LogH3 : Rat := ((814337445204039618819345073575961729527518542741 : Rat) / 5581706023958994908576478728218524226266545740087)
def q11EdgeS004G038082F00LogH4 : Rat := ((912506212466237176560796 : Rat) / 8036685421425557076244689)
def q11EdgeS004G038082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F00LogP1 : Rat := ((23883646894769785689225 : Rat) / 892965046825061897360521)
def q11EdgeS004G038082F00LogP2 : Rat := ((570428588994046426407601211041635608281100625 : Rat) / 797386574851284986939496961174074889466649391441)
def q11EdgeS004G038082F00LogP3 : Rat := ((13623914998215567281094130519859022339423339768074677912157203265625 : Rat) / 712038340149753421898145592715549699468463448756842289647612928828700761)
def q11EdgeS004G038082F00LogP4 : Rat := ((325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625 : Rat) / 635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481)
def q11EdgeS004G038082F00LogP5 : Rat := ((7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625 : Rat) / 567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601)
def q11EdgeS004G038082F00LogP6 : Rat := ((185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625 : Rat) / 506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121)
theorem q11EdgeS004G038082F00LogH6_exact : hsum (q11EdgeS004G038082F00LogY ^ 2) 6 0 = q11EdgeS004G038082F00LogH6 := by
  have hBridge1 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt2 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge6 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge8 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082F00LogH5_exact : hsum (q11EdgeS004G038082F00LogY ^ 2) 5 1 = q11EdgeS004G038082F00LogH5 := by
  have hBridge1 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt2 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge6 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge8 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23883646894769785689225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 892965046825061897360521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH6)) = q11EdgeS004G038082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 5 0 q11EdgeS004G038082F00LogH6 q11EdgeS004G038082F00LogH5 q11EdgeS004G038082F00LogH6_exact hBridge32
theorem q11EdgeS004G038082F00LogH4_exact : hsum (q11EdgeS004G038082F00LogY ^ 2) 4 2 = q11EdgeS004G038082F00LogH4 := by
  have hBridge1 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt2 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge6 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge8 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogH4 = N3.frac (912506212466237176560796) (8036685421425557076244689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23883646894769785689225 : Int) * (1 : Int) * (892965046825061897360521 : Int) = (2171240626797253244475 : Int) * 892965046825061897360521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH5) = N3.frac (2171240626797253244475) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8036685421425557076244689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 892965046825061897360521 + (2171240626797253244475 : Int) * 9) * (8036685421425557076244689 : Int) = (912506212466237176560796 : Int) * 9 * 892965046825061897360521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH5)) = N3.frac (912506212466237176560796) (8036685421425557076244689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8036685421425557076244689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8036685421425557076244689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (912506212466237176560796 : Int) * 8036685421425557076244689 = (912506212466237176560796 : Int) * 8036685421425557076244689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH5)) = q11EdgeS004G038082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 4 1 q11EdgeS004G038082F00LogH5 q11EdgeS004G038082F00LogH4 q11EdgeS004G038082F00LogH5_exact hBridge32
theorem q11EdgeS004G038082F00LogH3_exact : hsum (q11EdgeS004G038082F00LogY ^ 2) 3 3 = q11EdgeS004G038082F00LogH3 := by
  have hBridge1 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt2 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge6 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge8 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogH3 = N3.frac (814337445204039618819345073575961729527518542741) (5581706023958994908576478728218524226266545740087) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F00LogH4 = N3.frac (912506212466237176560796) (8036685421425557076244689) := rfl
  have hInt19 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8036685421425557076244689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (797386574851284986939496961174074889466649391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23883646894769785689225 : Int) * (912506212466237176560796 : Int) * (797386574851284986939496961174074889466649391441 : Int) = (2421552907536375982835444628840977151552735900 : Int) * 892965046825061897360521 * 8036685421425557076244689 := rfl
  have hBridge23 : ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH4) = N3.frac (2421552907536375982835444628840977151552735900) (797386574851284986939496961174074889466649391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (797386574851284986939496961174074889466649391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5581706023958994908576478728218524226266545740087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 797386574851284986939496961174074889466649391441 + (2421552907536375982835444628840977151552735900 : Int) * 7) * (5581706023958994908576478728218524226266545740087 : Int) = (814337445204039618819345073575961729527518542741 : Int) * 7 * 797386574851284986939496961174074889466649391441 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH4)) = N3.frac (814337445204039618819345073575961729527518542741) (5581706023958994908576478728218524226266545740087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5581706023958994908576478728218524226266545740087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5581706023958994908576478728218524226266545740087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (814337445204039618819345073575961729527518542741 : Int) * 5581706023958994908576478728218524226266545740087 = (814337445204039618819345073575961729527518542741 : Int) * 5581706023958994908576478728218524226266545740087 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH4)) = q11EdgeS004G038082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 3 2 q11EdgeS004G038082F00LogH4 q11EdgeS004G038082F00LogH3 q11EdgeS004G038082F00LogH4_exact hBridge32
theorem q11EdgeS004G038082F00LogH2_exact : hsum (q11EdgeS004G038082F00LogY ^ 2) 2 4 = q11EdgeS004G038082F00LogH2 := by
  have hBridge1 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt2 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge6 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge8 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogH2 = N3.frac (5081515121020485060035947710120616774592836973128996301490699743329233952) (24921341905241369766435095745044239481396220706489480137666452509004526635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F00LogH3 = N3.frac (814337445204039618819345073575961729527518542741) (5581706023958994908576478728218524226266545740087) := rfl
  have hInt19 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5581706023958994908576478728218524226266545740087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4984268381048273953287019149008847896279244141297896027533290501800905327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23883646894769785689225 : Int) * (814337445204039618819345073575961729527518542741 : Int) * (4984268381048273953287019149008847896279244141297896027533290501800905327 : Int) = (19449347994442221349785712222353775662718566366220054791481848305665725 : Int) * 892965046825061897360521 * 5581706023958994908576478728218524226266545740087 := rfl
  have hBridge23 : ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH3) = N3.frac (19449347994442221349785712222353775662718566366220054791481848305665725) (4984268381048273953287019149008847896279244141297896027533290501800905327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4984268381048273953287019149008847896279244141297896027533290501800905327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24921341905241369766435095745044239481396220706489480137666452509004526635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4984268381048273953287019149008847896279244141297896027533290501800905327 + (19449347994442221349785712222353775662718566366220054791481848305665725 : Int) * 5) * (24921341905241369766435095745044239481396220706489480137666452509004526635 : Int) = (5081515121020485060035947710120616774592836973128996301490699743329233952 : Int) * 5 * 4984268381048273953287019149008847896279244141297896027533290501800905327 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH3)) = N3.frac (5081515121020485060035947710120616774592836973128996301490699743329233952) (24921341905241369766435095745044239481396220706489480137666452509004526635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24921341905241369766435095745044239481396220706489480137666452509004526635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24921341905241369766435095745044239481396220706489480137666452509004526635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5081515121020485060035947710120616774592836973128996301490699743329233952 : Int) * 24921341905241369766435095745044239481396220706489480137666452509004526635 = (5081515121020485060035947710120616774592836973128996301490699743329233952 : Int) * 24921341905241369766435095745044239481396220706489480137666452509004526635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH3)) = q11EdgeS004G038082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 2 3 q11EdgeS004G038082F00LogH3 q11EdgeS004G038082F00LogH2 q11EdgeS004G038082F00LogH3_exact hBridge32
theorem q11EdgeS004G038082F00LogH1_exact : hsum (q11EdgeS004G038082F00LogY ^ 2) 1 5 = q11EdgeS004G038082F00LogH1 := by
  have hBridge1 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt2 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge6 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge8 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogH1 = N3.frac (4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687) (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F00LogH2 = N3.frac (5081515121020485060035947710120616774592836973128996301490699743329233952) (24921341905241369766435095745044239481396220706489480137666452509004526635) := rfl
  have hInt19 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24921341905241369766435095745044239481396220706489480137666452509004526635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4450777448271447406339286083076148894577553619187737491289349535122248173976466332411789508395367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23883646894769785689225 : Int) * (5081515121020485060035947710120616774592836973128996301490699743329233952 : Int) * (4450777448271447406339286083076148894577553619187737491289349535122248173976466332411789508395367 : Int) = (24273022568177323946848595886490453741035953675926551491108801143485469978786074008366318113440 : Int) * 892965046825061897360521 * 24921341905241369766435095745044239481396220706489480137666452509004526635 := rfl
  have hBridge23 : ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH2) = N3.frac (24273022568177323946848595886490453741035953675926551491108801143485469978786074008366318113440) (4450777448271447406339286083076148894577553619187737491289349535122248173976466332411789508395367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4450777448271447406339286083076148894577553619187737491289349535122248173976466332411789508395367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4450777448271447406339286083076148894577553619187737491289349535122248173976466332411789508395367 + (24273022568177323946848595886490453741035953675926551491108801143485469978786074008366318113440 : Int) * 3) * (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 : Int) = (4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687 : Int) * 3 * 4450777448271447406339286083076148894577553619187737491289349535122248173976466332411789508395367 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH2)) = N3.frac (4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687) (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687 : Int) * 13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 = (4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687 : Int) * 13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH2)) = q11EdgeS004G038082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 1 4 q11EdgeS004G038082F00LogH2 q11EdgeS004G038082F00LogH1 q11EdgeS004G038082F00LogH2_exact hBridge32
theorem q11EdgeS004G038082F00LogH0_exact : hsum (q11EdgeS004G038082F00LogY ^ 2) 0 6 = q11EdgeS004G038082F00LogH0 := by
  have hBridge1 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt2 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge6 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge8 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F00LogH0 = N3.frac (4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732) (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F00LogH1 = N3.frac (4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687) (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101) := rfl
  have hInt19 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23883646894769785689225 : Int) * (4523596515975979378179831870735620255800661480215517145762675938552704583912824554436888462735687 : Int) * (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) = (36013327293993707038699723614037851673408598197154720510252363669511187992169403994486225182998443092519206515432957525 : Int) * 892965046825061897360521 * 13352332344814342219017858249228446683732660857563212473868048605366744521929398997235368525186101 := rfl
  have hBridge23 : ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH1) = N3.frac (36013327293993707038699723614037851673408598197154720510252363669511187992169403994486225182998443092519206515432957525) (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 + (36013327293993707038699723614037851673408598197154720510252363669511187992169403994486225182998443092519206515432957525 : Int) * 1) * (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) = (4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732 : Int) * 1 * 3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH1)) = N3.frac (4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732) (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732 : Int) * 3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 = (4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732 : Int) * 3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F00LogY ^ 2) * q11EdgeS004G038082F00LogH1)) = q11EdgeS004G038082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 0 5 q11EdgeS004G038082F00LogH1 q11EdgeS004G038082F00LogH0 q11EdgeS004G038082F00LogH1_exact hBridge32
theorem q11EdgeS004G038082F00LogP0_exact : (q11EdgeS004G038082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F00LogP0 := by
  have hBridge1 : q11EdgeS004G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082F00LogP1_exact : (q11EdgeS004G038082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F00LogP1 := by
  have hBridge1 : q11EdgeS004G038082F00LogP1 = N3.frac (23883646894769785689225) (892965046825061897360521) := rfl
  have hBridge2 : q11EdgeS004G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt4 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge8 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge10 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23883646894769785689225 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 1 * 892965046825061897360521 := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogP0 * (q11EdgeS004G038082F00LogY ^ 2)) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23883646894769785689225 : Int) * 892965046825061897360521 = (23883646894769785689225 : Int) * 892965046825061897360521 := rfl
  have hBridge19 : (q11EdgeS004G038082F00LogP0 * (q11EdgeS004G038082F00LogY ^ 2)) = q11EdgeS004G038082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 0 q11EdgeS004G038082F00LogP0 q11EdgeS004G038082F00LogP1 q11EdgeS004G038082F00LogP0_exact hBridge19
theorem q11EdgeS004G038082F00LogP2_exact : (q11EdgeS004G038082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F00LogP2 := by
  have hBridge1 : q11EdgeS004G038082F00LogP2 = N3.frac (570428588994046426407601211041635608281100625) (797386574851284986939496961174074889466649391441) := rfl
  have hBridge2 : q11EdgeS004G038082F00LogP1 = N3.frac (23883646894769785689225) (892965046825061897360521) := rfl
  have hBridge3 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt4 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge8 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge10 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge9.trans hBridge8
  have hInt11 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797386574851284986939496961174074889466649391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23883646894769785689225 : Int) * (23883646894769785689225 : Int) * (797386574851284986939496961174074889466649391441 : Int) = (570428588994046426407601211041635608281100625 : Int) * 892965046825061897360521 * 892965046825061897360521 := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogP1 * (q11EdgeS004G038082F00LogY ^ 2)) = N3.frac (570428588994046426407601211041635608281100625) (797386574851284986939496961174074889466649391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797386574851284986939496961174074889466649391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797386574851284986939496961174074889466649391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570428588994046426407601211041635608281100625 : Int) * 797386574851284986939496961174074889466649391441 = (570428588994046426407601211041635608281100625 : Int) * 797386574851284986939496961174074889466649391441 := rfl
  have hBridge19 : (q11EdgeS004G038082F00LogP1 * (q11EdgeS004G038082F00LogY ^ 2)) = q11EdgeS004G038082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 1 q11EdgeS004G038082F00LogP1 q11EdgeS004G038082F00LogP2 q11EdgeS004G038082F00LogP1_exact hBridge19
theorem q11EdgeS004G038082F00LogP3_exact : (q11EdgeS004G038082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F00LogP3 := by
  have hBridge1 : q11EdgeS004G038082F00LogP3 = N3.frac (13623914998215567281094130519859022339423339768074677912157203265625) (712038340149753421898145592715549699468463448756842289647612928828700761) := rfl
  have hBridge2 : q11EdgeS004G038082F00LogP2 = N3.frac (570428588994046426407601211041635608281100625) (797386574851284986939496961174074889466649391441) := rfl
  have hBridge3 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt4 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge8 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge10 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge9.trans hBridge8
  have hInt11 : (797386574851284986939496961174074889466649391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712038340149753421898145592715549699468463448756842289647612928828700761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570428588994046426407601211041635608281100625 : Int) * (23883646894769785689225 : Int) * (712038340149753421898145592715549699468463448756842289647612928828700761 : Int) = (13623914998215567281094130519859022339423339768074677912157203265625 : Int) * 797386574851284986939496961174074889466649391441 * 892965046825061897360521 := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogP2 * (q11EdgeS004G038082F00LogY ^ 2)) = N3.frac (13623914998215567281094130519859022339423339768074677912157203265625) (712038340149753421898145592715549699468463448756842289647612928828700761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712038340149753421898145592715549699468463448756842289647612928828700761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712038340149753421898145592715549699468463448756842289647612928828700761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13623914998215567281094130519859022339423339768074677912157203265625 : Int) * 712038340149753421898145592715549699468463448756842289647612928828700761 = (13623914998215567281094130519859022339423339768074677912157203265625 : Int) * 712038340149753421898145592715549699468463448756842289647612928828700761 := rfl
  have hBridge19 : (q11EdgeS004G038082F00LogP2 * (q11EdgeS004G038082F00LogY ^ 2)) = q11EdgeS004G038082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 2 q11EdgeS004G038082F00LogP2 q11EdgeS004G038082F00LogP3 q11EdgeS004G038082F00LogP2_exact hBridge19
theorem q11EdgeS004G038082F00LogP4_exact : (q11EdgeS004G038082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F00LogP4 := by
  have hBridge1 : q11EdgeS004G038082F00LogP4 = N3.frac (325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625) (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481) := rfl
  have hBridge2 : q11EdgeS004G038082F00LogP3 = N3.frac (13623914998215567281094130519859022339423339768074677912157203265625) (712038340149753421898145592715549699468463448756842289647612928828700761) := rfl
  have hBridge3 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt4 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge8 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge10 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge9.trans hBridge8
  have hInt11 : (712038340149753421898145592715549699468463448756842289647612928828700761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13623914998215567281094130519859022339423339768074677912157203265625 : Int) * (23883646894769785689225 : Int) * (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 : Int) = (325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625 : Int) * 712038340149753421898145592715549699468463448756842289647612928828700761 * 892965046825061897360521 := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogP3 * (q11EdgeS004G038082F00LogY ^ 2)) = N3.frac (325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625) (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625 : Int) * 635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 = (325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625 : Int) * 635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 := rfl
  have hBridge19 : (q11EdgeS004G038082F00LogP3 * (q11EdgeS004G038082F00LogY ^ 2)) = q11EdgeS004G038082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 3 q11EdgeS004G038082F00LogP3 q11EdgeS004G038082F00LogP4 q11EdgeS004G038082F00LogP3_exact hBridge19
theorem q11EdgeS004G038082F00LogP5_exact : (q11EdgeS004G038082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F00LogP5 := by
  have hBridge1 : q11EdgeS004G038082F00LogP5 = N3.frac (7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625) (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601) := rfl
  have hBridge2 : q11EdgeS004G038082F00LogP4 = N3.frac (325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625) (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481) := rfl
  have hBridge3 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt4 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge8 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge10 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge9.trans hBridge8
  have hInt11 : (635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325388775141738743832396040416862948789176647664271128969162510202651004941127561375390625 : Int) * (23883646894769785689225 : Int) * (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 : Int) = (7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625 : Int) * 635825349753063915191326583296592699225364802741105355898478505017464024853780904630255644056481 * 892965046825061897360521 := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogP4 * (q11EdgeS004G038082F00LogY ^ 2)) = N3.frac (7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625) (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625 : Int) * 567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 = (7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625 : Int) * 567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 := rfl
  have hBridge19 : (q11EdgeS004G038082F00LogP4 * (q11EdgeS004G038082F00LogY ^ 2)) = q11EdgeS004G038082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 4 q11EdgeS004G038082F00LogP4 q11EdgeS004G038082F00LogP5 q11EdgeS004G038082F00LogP4_exact hBridge19
theorem q11EdgeS004G038082F00LogP6_exact : (q11EdgeS004G038082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F00LogP6 := by
  have hBridge1 : q11EdgeS004G038082F00LogP6 = N3.frac (185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625) (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121) := rfl
  have hBridge2 : q11EdgeS004G038082F00LogP5 = N3.frac (7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625) (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601) := rfl
  have hBridge3 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hInt4 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge8 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge10 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge9.trans hBridge8
  have hInt11 : (567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7771470609006932581430629253266013935927755703150143729120727546003584611415518732361887429199967311219228515625 : Int) * (23883646894769785689225 : Int) * (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 : Int) = (185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625 : Int) * 567769813214806077126942827602792115836949582642392881404766158426415852534209864359594612687579933561527384055343586601 * 892965046825061897360521 := rfl
  have hBridge15 : (q11EdgeS004G038082F00LogP5 * (q11EdgeS004G038082F00LogY ^ 2)) = N3.frac (185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625) (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625 : Int) * 506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 = (185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625 : Int) * 506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 := rfl
  have hBridge19 : (q11EdgeS004G038082F00LogP5 * (q11EdgeS004G038082F00LogY ^ 2)) = q11EdgeS004G038082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00LogY ^ 2) 5 q11EdgeS004G038082F00LogP5 q11EdgeS004G038082F00LogP6 q11EdgeS004G038082F00LogP5_exact hBridge19
def q11EdgeS004G038082F00LogPositive : QI := ⟨((1923475571567 : Rat) / 1099511627776), ((15027152905 : Rat) / 8589934592)⟩
theorem q11EdgeS004G038082F00LogPositive_exact : logPos q11EdgeS004G038082F00LogArgument q11EdgeS004G038082F00LogK = q11EdgeS004G038082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082F00LogArgument q11EdgeS004G038082F00LogK q11EdgeS004G038082F00LogDown q11EdgeS004G038082F00LogUp q11EdgeS004G038082F00LogY q11EdgeS004G038082F00LogH0 q11EdgeS004G038082F00LogP6 q11EdgeS004G038082F00LogPositive
    q11EdgeS004G038082F00LogDown_exact q11EdgeS004G038082F00LogUp_exact q11EdgeS004G038082F00LogY_exact q11EdgeS004G038082F00LogH0_exact q11EdgeS004G038082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F00LogDown = N3.frac (395212464323) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082F00LogUp = N3.frac (790424928647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082F00LogY = N3.frac (-154543349565) (944968278211) := rfl
  have hBridge7 : q11EdgeS004G038082F00LogH0 = N3.frac (4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732) (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207) := rfl
  have hBridge8 : q11EdgeS004G038082F00LogP6 = N3.frac (185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625) (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (395212464323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395212464322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (944968278211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944968278210 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-154543349565 : Int) * 1 < (0 : Int) * 944968278211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154543349564 rfl
  have hBridge16 : q11EdgeS004G038082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082F00LogY) = N3.frac (154543349565) (944968278211) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154543349565) (944968278211))
  have hInt18 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-154543349565 : Int) * (4010402019797636246927299516833582662532055676693904890343615472654422155731638454511648513996057978023210894902838063732 : Int) * (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 : Int) = (-619780961241768149069600306371467967347014908461348766973236358956375061656315470005790047662905583129648169014685779593922224476580 : Int) * 944968278211 * 3974388692503642539888599793219544810858647078496750169833363108984910967739469050517162288813059534930691688387405106207 := rfl
  have hBridge22 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0) = N3.frac (-619780961241768149069600306371467967347014908461348766973236358956375061656315470005790047662905583129648169014685779593922224476580) (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-619780961241768149069600306371467967347014908461348766973236358956375061656315470005790047662905583129648169014685779593922224476580 : Int) * (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 : Int) = (-1239561922483536298139200612742935934694029816922697533946472717912750123312630940011580095325811166259296338029371559187844448953160 : Int) * 1 * 3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) = N3.frac (-1239561922483536298139200612742935934694029816922697533946472717912750123312630940011580095325811166259296338029371559187844448953160) (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (479097592059294999971764427761486831820790375031146153189907271502766649746089831071661064054066472284459555011429242105004552212505904877650658899821232531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154543349565 : Int) * (185611059878603080631999282531232058472832483127869318705424699699307766674534263189992908872641538004311218717297625616723164306640625 : Int) * (479097592059294999971764427761486831820790375031146153189907271502766649746089831071661064054066472284459555011429242105004552212505904877650658899821232531 : Int) = (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125 : Int) * 944968278211 * 506998597843215955897776561201196192331165193303208742635623401113418234882968826506316481516042694805226622017386307288651695220821367281979121 := rfl
  have hBridge32 : ((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) = N3.frac (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125) (479097592059294999971764427761486831820790375031146153189907271502766649746089831071661064054066472284459555011429242105004552212505904877650658899821232531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (944968278211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-154543349565 : Int) * (-154543349565 : Int) * (892965046825061897360521 : Int) = (23883646894769785689225 : Int) * 944968278211 * 944968278211 := rfl
  have hBridge37 : (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) = N3.frac (23883646894769785689225) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082F00LogY ^ 2) = (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogY) := pow_two q11EdgeS004G038082F00LogY
  have hBridge39 : (q11EdgeS004G038082F00LogY ^ 2) = N3.frac (23883646894769785689225) (892965046825061897360521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 892965046825061897360521 - (23883646894769785689225 : Int) * 1) * (892965046825061897360521 : Int) = (869081399930292111671296 : Int) * 1 * 892965046825061897360521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2)) = N3.frac (869081399930292111671296) (892965046825061897360521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (479097592059294999971764427761486831820790375031146153189907271502766649746089831071661064054066472284459555011429242105004552212505904877650658899821232531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (892965046825061897360521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (466283431239044722537527410757709455397507786313461646404140054264694311266050452717276589395867552672032022701815967576537992433457498381130799320511021056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (869081399930292111671296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125 : Int) * 892965046825061897360521 * (466283431239044722537527410757709455397507786313461646404140054264694311266050452717276589395867552672032022701815967576537992433457498381130799320511021056 : Int) = (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125 : Int) * 479097592059294999971764427761486831820790375031146153189907271502766649746089831071661064054066472284459555011429242105004552212505904877650658899821232531 * (869081399930292111671296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))) = N3.frac (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125) (466283431239044722537527410757709455397507786313461646404140054264694311266050452717276589395867552672032022701815967576537992433457498381130799320511021056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (466283431239044722537527410757709455397507786313461646404140054264694311266050452717276589395867552672032022701815967576537992433457498381130799320511021056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125 : Int) * (233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 : Int) = (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125 : Int) * 1 * 466283431239044722537527410757709455397507786313461646404140054264694311266050452717276589395867552672032022701815967576537992433457498381130799320511021056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2)))) = N3.frac (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125) (233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G038082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G038082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((790424928647 : Int) * 549755813888 - (395212464323 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G038082F00LogUp - q11EdgeS004G038082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790424928646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (395212464323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (790424928646 : Int) = (1 : Int) * 1099511627776 * (395212464323 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082F00LogUp - q11EdgeS004G038082F00LogDown) / q11EdgeS004G038082F00LogDown) = N3.frac (1) (790424928646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1239561922483536298139200612742935934694029816922697533946472717912750123312630940011580095325811166259296338029371559187844448953160 : Int) * 233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 - (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125 : Int) * 3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677) * (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) = (-538640105646932663803962652038397764799389886196430746647207785725037231694434387711876224724621722887778135173532325106398184987099550050753742584045794555 : Int) * 3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 * 233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) = N3.frac (-538640105646932663803962652038397764799389886196430746647207785725037231694434387711876224724621722887778135173532325106398184987099550050753742584045794555) (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-538640105646932663803962652038397764799389886196430746647207785725037231694434387711876224724621722887778135173532325106398184987099550050753742584045794555 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696) * (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 : Int) = (1361366212013844289286792230977793353953227647490108725716978457587156174365361762939829393626753268590594123528364010390458622490719146124103333185241568515048284891836873 : Int) * 1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) + ((q11EdgeS004G038082F00LogK : Rat) * L2.lo)) = N3.frac (1361366212013844289286792230977793353953227647490108725716978457587156174365361762939829393626753268590594123528364010390458622490719146124103333185241568515048284891836873) (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1239561922483536298139200612742935934694029816922697533946472717912750123312630940011580095325811166259296338029371559187844448953160 : Int) * 233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 + (28684954909949102353996946245053394042701470495717272714330842627415270573702006219740786125775831272739501151278497867829746691274092960205078125 : Int) * 3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677) * (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) = (-538640105245343295064675219082440517368642369598610159707165967724405434910620599680048137648250717126916497355179308988499214837483096372916441141174700805 : Int) * 3755671239696434613764345034346323892230255386267979370146454969881037261163895835494525827165336775574492135994734746350578378955677 * 233141715619522361268763705378854727698753893156730823202070027132347155633025226358638294697933776336016011350907983788268996216728749190565399660255510528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) = N3.frac (-538640105245343295064675219082440517368642369598610159707165967724405434910620599680048137648250717126916497355179308988499214837483096372916441141174700805) (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790424928646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-538640105245343295064675219082440517368642369598610159707165967724405434910620599680048137648250717126916497355179308988499214837483096372916441141174700805 : Int) * 790424928646 + (1 : Int) * 1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696) * (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) = (-538640105243278592965600151737298724936850054993176255657790118906897376948895707513999325679047570321834581216181736465503173856520460918414127240561658629 : Int) * 1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 * 790424928646 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) + ((q11EdgeS004G038082F00LogUp - q11EdgeS004G038082F00LogDown) / q11EdgeS004G038082F00LogDown)) = N3.frac (-538640105243278592965600151737298724936850054993176255657790118906897376948895707513999325679047570321834581216181736465503173856520460918414127240561658629) (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-538640105243278592965600151737298724936850054993176255657790118906897376948895707513999325679047570321834581216181736465503173856520460918414127240561658629 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696) * (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 : Int) = (1361366212206321549324814499430012844695521896555608241379692223005414460857128764457914963634968067670238783594018382579003538342764280092405709104600508476959425997901367 : Int) * 1631992009336656528881345937651983093891277252097115762414490189926430089431176584510468062885536434352112079456355886517882973517101244333957797621788573696 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) + ((q11EdgeS004G038082F00LogUp - q11EdgeS004G038082F00LogDown) / q11EdgeS004G038082F00LogDown)) + ((q11EdgeS004G038082F00LogK : Rat) * L2.hi)) = N3.frac (1361366212206321549324814499430012844695521896555608241379692223005414460857128764457914963634968067670238783594018382579003538342764280092405709104600508476959425997901367) (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923475571567 : Int) * 778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 ≤ (1361366212013844289286792230977793353953227647490108725716978457587156174365361762939829393626753268590594123528364010390458622490719146124103333185241568515048284891836873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118338688002875412264921782831397706517577404900078538626542569980103193033554947758182866360333644124525737688409135950678067667283949034598531056554872660548326887784448 rfl
  have hInt115 : (1361366212013844289286792230977793353953227647490108725716978457587156174365361762939829393626753268590594123528364010390458622490719146124103333185241568515048284891836873 : Int) * 1099511627776 < ((1923475571567 : Int)+1) * 778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659855743939423729085512490722442498623145466926625373352412789443739279725299243311643289724459653811013545804802556152652055050144851707530698308693127339451673112215551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) + ((q11EdgeS004G038082F00LogK : Rat) * L2.lo))) = N3.frac (1923475571567) 1099511627776 := root129_rdn_cert (1923475571567 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923475571840 : Int)-1) * 778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 < (1361366212206321549324814499430012844695521896555608241379692223005414460857128764457914963634968067670238783594018382579003538342764280092405709104600508476959425997901367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80438693967809002582703722280574227011895576886634084942070858058238864298143159754527839209443462111662423173192893215975916634785881638060731647873070059145190065569791 rfl
  have hInt119 : (1361366212206321549324814499430012844695521896555608241379692223005414460857128764457914963634968067670238783594018382579003538342764280092405709104600508476959425997901367 : Int) * 1099511627776 ≤ (1923475571840 : Int) * 778194431942299141350434273553840205140722871826703911978955359423842472758854191069826156084793297935539283493211692103330122717428800742129229365248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697755737974490138767730551273265978128827294940069827036884501365603608460711031315298316875349835823876860320018798887354206082642919104068497717374929940854809934430208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) + ((q11EdgeS004G038082F00LogUp - q11EdgeS004G038082F00LogDown) / q11EdgeS004G038082F00LogDown)) + ((q11EdgeS004G038082F00LogK : Rat) * L2.hi))) = N3.frac (1923475571840) 1099511627776 := root129_rup_cert (1923475571840 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082F00LogPositive.lo = N3.frac (1923475571567) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G038082F00LogPositive.hi = N3.frac (15027152905) (8589934592) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923475571567 : Int) * 1099511627776 = (1923475571567 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) + ((q11EdgeS004G038082F00LogK : Rat) * L2.lo))) = q11EdgeS004G038082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923475571840 : Int) * 8589934592 = (15027152905 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082F00LogY * q11EdgeS004G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F00LogY) * q11EdgeS004G038082F00LogP6) / ((1 : Rat) - (q11EdgeS004G038082F00LogY ^ 2))))) + ((q11EdgeS004G038082F00LogUp - q11EdgeS004G038082F00LogDown) / q11EdgeS004G038082F00LogDown)) + ((q11EdgeS004G038082F00LogK : Rat) * L2.hi))) = q11EdgeS004G038082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082F00LogValue : QI := ⟨((1923475571567 : Rat) / 1099511627776), ((15027152905 : Rat) / 8589934592)⟩
theorem q11EdgeS004G038082F00LogValue_exact : logI q11EdgeS004G038082F00LogArgument = q11EdgeS004G038082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082F00LogArgument q11EdgeS004G038082F00LogK q11EdgeS004G038082F00LogPositive q11EdgeS004G038082F00LogValue q11EdgeS004G038082F00LogK_exact q11EdgeS004G038082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F00LogArgument = N3.frac (458649377564060386820637516203981571552361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (458649377564060386820637516203981571552361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458649377564060386820637516203981571552360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F00LogPositive.lo = N3.frac (1923475571567) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082F00LogPositive.hi = N3.frac (15027152905) (8589934592) := rfl
  have hBridge11 : q11EdgeS004G038082F00LogValue.lo = N3.frac (1923475571567) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082F00LogValue.hi = N3.frac (15027152905) (8589934592) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1923475571567 : Int) * 1099511627776 = (1923475571567 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082F00LogPositive.lo = q11EdgeS004G038082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15027152905 : Int) * 8589934592 = (15027152905 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS004G038082F00LogPositive.hi = q11EdgeS004G038082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082F00AtanMagnitude : Rat := ((610103592168811695981 : Rat) / 293977863770000000000)
def q11EdgeS004G038082F00AtanReduced : Rat := ((293977863770000000000 : Rat) / 610103592168811695981)
def q11EdgeS004G038082F00AtanRatio : Rat := ((-22147864628811695981 : Rat) / 1514185048107623391962)
def q11EdgeS004G038082F00AtanDown : Rat := ((-1005154337 : Rat) / 68719476736)
def q11EdgeS004G038082F00AtanUp : Rat := ((-16082469391 : Rat) / 1099511627776)
def q11EdgeS004G038082F00AtanIndex : Nat := 2
theorem q11EdgeS004G038082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082F00AtanArgument = q11EdgeS004G038082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082F00AtanArgument = N3.frac (610103592168811695981) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (610103592168811695981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610103592168811695981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082F00AtanMagnitude = N3.frac (610103592168811695981) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (610103592168811695981 : Int) * 293977863770000000000 = (610103592168811695981 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082F00AtanArgument = q11EdgeS004G038082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082F00AtanMagnitude = q11EdgeS004G038082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G038082F00AtanMagnitude = N3.frac (610103592168811695981) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (610103592168811695981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316125728398811695980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (610103592168811695981 : Int) = (293977863770000000000 : Int) * 1 * (610103592168811695981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082F00AtanMagnitude) = N3.frac (293977863770000000000) (610103592168811695981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082F00AtanReduced = N3.frac (293977863770000000000) (610103592168811695981) := rfl
  have hInt14 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 610103592168811695981 = (293977863770000000000 : Int) * 610103592168811695981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082F00AtanMagnitude) = q11EdgeS004G038082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082F00AtanIndex_exact : atIdx q11EdgeS004G038082F00AtanReduced = q11EdgeS004G038082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G038082F00AtanReduced = N3.frac (293977863770000000000) (610103592168811695981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (610103592168811695981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610103592168811695980 rfl
  have hInt12 : (1 : Int) * 610103592168811695981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1741719317991188304019 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (610103592168811695981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610103592168811695980 rfl
  have hInt24 : (3 : Int) * 610103592168811695981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521512133653564912057 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (610103592168811695981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610103592168811695980 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (293977863770000000000 : Int) * 8 < (5 : Int) * 610103592168811695981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698695050684058479904 rfl
  have hBridge37 : q11EdgeS004G038082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G038082F00AtanIndex]
theorem q11EdgeS004G038082F00AtanRatio_exact : (q11EdgeS004G038082F00AtanReduced - (q11EdgeS004G038082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082F00AtanReduced * ((q11EdgeS004G038082F00AtanIndex : Rat) / 4)) = q11EdgeS004G038082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G038082F00AtanReduced = N3.frac (293977863770000000000) (610103592168811695981) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G038082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G038082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220207184337623391962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 2 - (1 : Int) * 610103592168811695981) * (1220207184337623391962 : Int) = (-22147864628811695981 : Int) * 610103592168811695981 * 2 := rfl
  have hBridge16 : (q11EdgeS004G038082F00AtanReduced - ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-22147864628811695981) (1220207184337623391962) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (1 : Int) * (610103592168811695981 : Int) = (146988931885000000000 : Int) * 610103592168811695981 * 2 := rfl
  have hBridge22 : (q11EdgeS004G038082F00AtanReduced * ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (146988931885000000000) (610103592168811695981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 610103592168811695981 + (146988931885000000000 : Int) * 1) * (610103592168811695981 : Int) = (757092524053811695981 : Int) * 1 * 610103592168811695981 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082F00AtanReduced * ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (757092524053811695981) (610103592168811695981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1220207184337623391962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (610103592168811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1514185048107623391962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (757092524053811695981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-22147864628811695981 : Int) * 610103592168811695981 * (1514185048107623391962 : Int) = (-22147864628811695981 : Int) * 1220207184337623391962 * (757092524053811695981 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082F00AtanReduced - ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F00AtanReduced * ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-22147864628811695981) (1514185048107623391962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082F00AtanRatio = N3.frac (-22147864628811695981) (1514185048107623391962) := rfl
  have hInt35 : (1514185048107623391962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1514185048107623391962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-22147864628811695981 : Int) * 1514185048107623391962 = (-22147864628811695981 : Int) * 1514185048107623391962 := rfl
  have hBridge38 : ((q11EdgeS004G038082F00AtanReduced - ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F00AtanReduced * ((q11EdgeS004G038082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082F00AtanDown_exact : rdn q11EdgeS004G038082F00AtanRatio = q11EdgeS004G038082F00AtanDown := by
  have hBridge1 : q11EdgeS004G038082F00AtanRatio = N3.frac (-22147864628811695981) (1514185048107623391962) := rfl
  have hInt2 : 0 < (1514185048107623391962 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-16082469392 : Int) * 1514185048107623391962 ≤ (-22147864628811695981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227658846435536658848 rfl
  have hInt4 : (-22147864628811695981 : Int) * 1099511627776 < ((-16082469392 : Int)+1) * 1514185048107623391962 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286526201672086733113 rfl
  have hBridge5 : (rdn q11EdgeS004G038082F00AtanRatio) = N3.frac (-16082469392) 1099511627776 := root129_rdn_cert (-16082469392 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16082469392 : Int) * 68719476736 = (-1005154337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082F00AtanRatio) = q11EdgeS004G038082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082F00AtanUp_exact : rup q11EdgeS004G038082F00AtanRatio = q11EdgeS004G038082F00AtanUp := by
  have hBridge1 : q11EdgeS004G038082F00AtanRatio = N3.frac (-22147864628811695981) (1514185048107623391962) := rfl
  have hInt2 : 0 < (1514185048107623391962 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-16082469391 : Int)-1) * 1514185048107623391962 < (-22147864628811695981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227658846435536658847 rfl
  have hInt4 : (-22147864628811695981 : Int) * 1099511627776 ≤ (-16082469391 : Int) * 1514185048107623391962 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1286526201672086733114 rfl
  have hBridge5 : (rup q11EdgeS004G038082F00AtanRatio) = N3.frac (-16082469391) 1099511627776 := root129_rup_cert (-16082469391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F00AtanUp = N3.frac (-16082469391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16082469391 : Int) * 1099511627776 = (-16082469391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082F00AtanRatio) = q11EdgeS004G038082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082F00AtanH0 : Rat := ((739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663 : Rat) / (315 * 2 ^ 360))
def q11EdgeS004G038082F00AtanH1 : Rat := ((52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033 : Rat) / (315 * 2 ^ 288))
def q11EdgeS004G038082F00AtanH2 : Rat := ((6633660638511477764079324774877763204761817720317429429249694918063 : Rat) / (315 * 2 ^ 216))
def q11EdgeS004G038082F00AtanH3 : Rat := ((200673314420089396100628718482824440208319389 : Rat) / (63 * 2 ^ 144))
def q11EdgeS004G038082F00AtanH4 : Rat := ((4721539844945035287685 : Rat) / (9 * 2 ^ 72))
def q11EdgeS004G038082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F00AtanP1 : Rat := ((1010335241189909569 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G038082F00AtanP2 : Rat := ((1020777299590272741363707902397765761 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G038082F00AtanP3 : Rat := ((1031327279182722788411605065127481387987737163234467009 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G038082F00AtanP4 : Rat := ((1041986295358809430553564567666120716372181852309424506999704444623909121 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G038082F00AtanP5 : Rat := ((1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G038082F00AtanP6 : Rat := ((1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G038082F00AtanH6_exact : hsum (-q11EdgeS004G038082F00AtanDown ^ 2) 6 0 = q11EdgeS004G038082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge8 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (-1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082F00AtanH5_exact : hsum (-q11EdgeS004G038082F00AtanDown ^ 2) 5 1 = q11EdgeS004G038082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge8 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (-1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1010335241189909569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH6)) = q11EdgeS004G038082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F00AtanDown ^ 2) 5 0 q11EdgeS004G038082F00AtanH6 q11EdgeS004G038082F00AtanH5 q11EdgeS004G038082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3465a16a9061f28 : q11EdgeS004G038082F00AtanH4 = N3.frac (4721539844945035287685) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanH4_exact : hsum (-q11EdgeS004G038082F00AtanDown ^ 2) 4 2 = q11EdgeS004G038082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge8 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (-1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F00AtanH4 = N3.frac (4721539844945035287685) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e3465a16a9061f28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1010335241189909569 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-91848658289991779 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH5) = N3.frac (-91848658289991779) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-91848658289991779 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4721539844945035287685 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH5)) = N3.frac (4721539844945035287685) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4721539844945035287685 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4721539844945035287685 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH5)) = q11EdgeS004G038082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F00AtanDown ^ 2) 4 1 q11EdgeS004G038082F00AtanH5 q11EdgeS004G038082F00AtanH4 q11EdgeS004G038082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc0d736bc66fdbc3 : q11EdgeS004G038082F00AtanH3 = N3.frac (200673314420089396100628718482824440208319389) (((63 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanH3_exact : hsum (-q11EdgeS004G038082F00AtanDown ^ 2) 3 3 = q11EdgeS004G038082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge8 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (-1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F00AtanH3 = N3.frac (200673314420089396100628718482824440208319389) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dc0d736bc66fdbc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F00AtanH4 = N3.frac (4721539844945035287685) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e3465a16a9061f28
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1010335241189909569 : Int) * (4721539844945035287685 : Int) * (((9 * 2 ^ 144 : Nat) : Int) : Int) = (-4770338098030310456106567287259049357765 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH4) = N3.frac (-4770338098030310456106567287259049357765) (((9 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 144 : Nat) : Int) + (-4770338098030310456106567287259049357765 : Int) * 7) * (((63 * 2 ^ 144 : Nat) : Int) : Int) = (200673314420089396100628718482824440208319389 : Int) * 7 * ((9 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH4)) = N3.frac (200673314420089396100628718482824440208319389) (((63 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (200673314420089396100628718482824440208319389 : Int) * ((63 * 2 ^ 144 : Nat) : Int) = (200673314420089396100628718482824440208319389 : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH4)) = q11EdgeS004G038082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F00AtanDown ^ 2) 3 2 q11EdgeS004G038082F00AtanH4 q11EdgeS004G038082F00AtanH3 q11EdgeS004G038082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85a21fa1cca5f0a9 : q11EdgeS004G038082F00AtanH2 = N3.frac (6633660638511477764079324774877763204761817720317429429249694918063) (((315 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanH2_exact : hsum (-q11EdgeS004G038082F00AtanDown ^ 2) 2 4 = q11EdgeS004G038082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge8 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (-1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F00AtanH2 = N3.frac (6633660638511477764079324774877763204761817720317429429249694918063) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_85a21fa1cca5f0a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F00AtanH3 = N3.frac (200673314420089396100628718482824440208319389) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dc0d736bc66fdbc3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1010335241189909569 : Int) * (200673314420089396100628718482824440208319389 : Int) * (((63 * 2 ^ 216 : Nat) : Int) : Int) = (-202747321524999577902193838694806265714657983432915954379333341 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH3) = N3.frac (-202747321524999577902193838694806265714657983432915954379333341) (((63 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 216 : Nat) : Int) + (-202747321524999577902193838694806265714657983432915954379333341 : Int) * 5) * (((315 * 2 ^ 216 : Nat) : Int) : Int) = (6633660638511477764079324774877763204761817720317429429249694918063 : Int) * 5 * ((63 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH3)) = N3.frac (6633660638511477764079324774877763204761817720317429429249694918063) (((315 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (6633660638511477764079324774877763204761817720317429429249694918063 : Int) * ((315 * 2 ^ 216 : Nat) : Int) = (6633660638511477764079324774877763204761817720317429429249694918063 : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH3)) = q11EdgeS004G038082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F00AtanDown ^ 2) 2 3 q11EdgeS004G038082F00AtanH3 q11EdgeS004G038082F00AtanH2 q11EdgeS004G038082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_32cdbd928c8622c5 : q11EdgeS004G038082F00AtanH1 = N3.frac (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033) (((315 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanH1_exact : hsum (-q11EdgeS004G038082F00AtanDown ^ 2) 1 5 = q11EdgeS004G038082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge8 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (-1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F00AtanH1 = N3.frac (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_32cdbd928c8622c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F00AtanH2 = N3.frac (6633660638511477764079324774877763204761817720317429429249694918063) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_85a21fa1cca5f0a9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1010335241189909569 : Int) * (6633660638511477764079324774877763204761817720317429429249694918063 : Int) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (-6702221121182503400789205283272783882832021491955356209823528530314381913453834644847 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH2) = N3.frac (-6702221121182503400789205283272783882832021491955356209823528530314381913453834644847) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 288 : Nat) : Int) + (-6702221121182503400789205283272783882832021491955356209823528530314381913453834644847 : Int) * 3) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033 : Int) * 3 * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH2)) = N3.frac (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033 : Int) * ((315 * 2 ^ 288 : Nat) : Int) = (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033 : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH2)) = q11EdgeS004G038082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F00AtanDown ^ 2) 1 4 q11EdgeS004G038082F00AtanH2 q11EdgeS004G038082F00AtanH1 q11EdgeS004G038082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ff60cb8447ff0cd : q11EdgeS004G038082F00AtanH0 = N3.frac (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663) (((315 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanH0_exact : hsum (-q11EdgeS004G038082F00AtanDown ^ 2) 0 6 = q11EdgeS004G038082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge8 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (-1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F00AtanH0 = N3.frac (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2ff60cb8447ff0cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F00AtanH1 = N3.frac (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_32cdbd928c8622c5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1010335241189909569 : Int) * (52212237601906414922914346850132915426665063812229554975038894045251432804402550596326033 : Int) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (-52751863670586983320092303883532461823857514634400739548966681713954013394401722918270305951877922910509777 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH1) = N3.frac (-52751863670586983320092303883532461823857514634400739548966681713954013394401722918270305951877922910509777) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 360 : Nat) : Int) + (-52751863670586983320092303883532461823857514634400739548966681713954013394401722918270305951877922910509777 : Int) * 1) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663 : Int) * 1 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH1)) = N3.frac (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663 : Int) * ((315 * 2 ^ 360 : Nat) : Int) = (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663 : Int) * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F00AtanDown ^ 2)) * q11EdgeS004G038082F00AtanH1)) = q11EdgeS004G038082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F00AtanDown ^ 2) 0 5 q11EdgeS004G038082F00AtanH1 q11EdgeS004G038082F00AtanH0 q11EdgeS004G038082F00AtanH1_exact hBridge33
theorem q11EdgeS004G038082F00AtanP0_exact : (q11EdgeS004G038082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81806b5eacd23e80 : q11EdgeS004G038082F00AtanP1 = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanP1_exact : (q11EdgeS004G038082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G038082F00AtanP1 = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_81806b5eacd23e80
  have hBridge2 : q11EdgeS004G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge10 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1010335241189909569 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00AtanP0 * (q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1010335241189909569 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (1010335241189909569 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F00AtanP0 * (q11EdgeS004G038082F00AtanDown ^ 2)) = q11EdgeS004G038082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00AtanDown ^ 2) 0 q11EdgeS004G038082F00AtanP0 q11EdgeS004G038082F00AtanP1 q11EdgeS004G038082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f97068d8b3b59f4 : q11EdgeS004G038082F00AtanP2 = N3.frac (1020777299590272741363707902397765761) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanP2_exact : (q11EdgeS004G038082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G038082F00AtanP2 = N3.frac (1020777299590272741363707902397765761) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5f97068d8b3b59f4
  have hBridge2 : q11EdgeS004G038082F00AtanP1 = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_81806b5eacd23e80
  have hBridge3 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge10 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1010335241189909569 : Int) * (1010335241189909569 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1020777299590272741363707902397765761 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00AtanP1 * (q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (1020777299590272741363707902397765761) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1020777299590272741363707902397765761 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1020777299590272741363707902397765761 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F00AtanP1 * (q11EdgeS004G038082F00AtanDown ^ 2)) = q11EdgeS004G038082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00AtanDown ^ 2) 1 q11EdgeS004G038082F00AtanP1 q11EdgeS004G038082F00AtanP2 q11EdgeS004G038082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c4fc3066e85f4950 : q11EdgeS004G038082F00AtanP3 = N3.frac (1031327279182722788411605065127481387987737163234467009) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanP3_exact : (q11EdgeS004G038082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G038082F00AtanP3 = N3.frac (1031327279182722788411605065127481387987737163234467009) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c4fc3066e85f4950
  have hBridge2 : q11EdgeS004G038082F00AtanP2 = N3.frac (1020777299590272741363707902397765761) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5f97068d8b3b59f4
  have hBridge3 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge10 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1020777299590272741363707902397765761 : Int) * (1010335241189909569 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1031327279182722788411605065127481387987737163234467009 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00AtanP2 * (q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (1031327279182722788411605065127481387987737163234467009) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1031327279182722788411605065127481387987737163234467009 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1031327279182722788411605065127481387987737163234467009 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F00AtanP2 * (q11EdgeS004G038082F00AtanDown ^ 2)) = q11EdgeS004G038082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00AtanDown ^ 2) 2 q11EdgeS004G038082F00AtanP2 q11EdgeS004G038082F00AtanP3 q11EdgeS004G038082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_546fd781ca929ffc : q11EdgeS004G038082F00AtanP4 = N3.frac (1041986295358809430553564567666120716372181852309424506999704444623909121) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanP4_exact : (q11EdgeS004G038082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G038082F00AtanP4 = N3.frac (1041986295358809430553564567666120716372181852309424506999704444623909121) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_546fd781ca929ffc
  have hBridge2 : q11EdgeS004G038082F00AtanP3 = N3.frac (1031327279182722788411605065127481387987737163234467009) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c4fc3066e85f4950
  have hBridge3 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge10 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1031327279182722788411605065127481387987737163234467009 : Int) * (1010335241189909569 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1041986295358809430553564567666120716372181852309424506999704444623909121 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00AtanP3 * (q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (1041986295358809430553564567666120716372181852309424506999704444623909121) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1041986295358809430553564567666120716372181852309424506999704444623909121 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1041986295358809430553564567666120716372181852309424506999704444623909121 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F00AtanP3 * (q11EdgeS004G038082F00AtanDown ^ 2)) = q11EdgeS004G038082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00AtanDown ^ 2) 3 q11EdgeS004G038082F00AtanP3 q11EdgeS004G038082F00AtanP4 q11EdgeS004G038082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_464a647bd42af9f0 : q11EdgeS004G038082F00AtanP5 = N3.frac (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanP5_exact : (q11EdgeS004G038082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G038082F00AtanP5 = N3.frac (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_464a647bd42af9f0
  have hBridge2 : q11EdgeS004G038082F00AtanP4 = N3.frac (1041986295358809430553564567666120716372181852309424506999704444623909121) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_546fd781ca929ffc
  have hBridge3 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge10 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1041986295358809430553564567666120716372181852309424506999704444623909121 : Int) * (1010335241189909569 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00AtanP4 * (q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F00AtanP4 * (q11EdgeS004G038082F00AtanDown ^ 2)) = q11EdgeS004G038082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00AtanDown ^ 2) 4 q11EdgeS004G038082F00AtanP4 q11EdgeS004G038082F00AtanP5 q11EdgeS004G038082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e52f60459c0626a : q11EdgeS004G038082F00AtanP6 = N3.frac (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanP6_exact : (q11EdgeS004G038082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G038082F00AtanP6 = N3.frac (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9e52f60459c0626a
  have hBridge2 : q11EdgeS004G038082F00AtanP5 = N3.frac (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_464a647bd42af9f0
  have hBridge3 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1005154337 : Int) * (-1005154337 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1010335241189909569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F00AtanDown ^ 2) = (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanDown) := pow_two q11EdgeS004G038082F00AtanDown
  have hBridge10 : (q11EdgeS004G038082F00AtanDown ^ 2) = N3.frac (1010335241189909569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1052755475037923075746906620191573759970125318597081115012557039750219730333544109264278849 : Int) * (1010335241189909569 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F00AtanP5 * (q11EdgeS004G038082F00AtanDown ^ 2)) = N3.frac (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F00AtanP5 * (q11EdgeS004G038082F00AtanDown ^ 2)) = q11EdgeS004G038082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F00AtanDown ^ 2) 5 q11EdgeS004G038082F00AtanP5 q11EdgeS004G038082F00AtanP6 q11EdgeS004G038082F00AtanP5_exact hBridge19
def q11EdgeS004G038082F00AtanSeries : QI := ⟨((-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243 : Rat) / (4095 * 2 ^ 468)), ((-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813 : Rat) / (4095 * 2 ^ 468))⟩
def q11EdgeS004G038082F00AtanShifted : QI := ⟨((133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373 : Rat) / (390529632568359375 * 2 ^ 468)), ((26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951 : Rat) / (78105926513671875 * 2 ^ 468))⟩
def q11EdgeS004G038082F00AtanPositive : QI := ⟨((66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721 : Rat) / (78105926513671875 * 2 ^ 468)), ((333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147 : Rat) / (390529632568359375 * 2 ^ 468))⟩
def q11EdgeS004G038082F00AtanValue : QI := ⟨((1233404211499 : Rat) / 1099511627776), ((1233404211501 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b2299514b43a3f0a : q11EdgeS004G038082F00AtanSeries.lo = N3.frac (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_baa6679ff5bc7d66 : q11EdgeS004G038082F00AtanSeries.hi = N3.frac (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanSeries_exact : atser q11EdgeS004G038082F00AtanRatio = q11EdgeS004G038082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082F00AtanRatio q11EdgeS004G038082F00AtanDown q11EdgeS004G038082F00AtanUp q11EdgeS004G038082F00AtanH0 q11EdgeS004G038082F00AtanP6 q11EdgeS004G038082F00AtanSeries
    q11EdgeS004G038082F00AtanDown_exact q11EdgeS004G038082F00AtanUp_exact q11EdgeS004G038082F00AtanH0_exact q11EdgeS004G038082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F00AtanDown = N3.frac (-1005154337) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G038082F00AtanUp = N3.frac (-16082469391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082F00AtanH0 = N3.frac (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2ff60cb8447ff0cd
  have hBridge7 : q11EdgeS004G038082F00AtanP6 = N3.frac (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9e52f60459c0626a
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1005154337 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005154336 rfl
  have hBridge11 : q11EdgeS004G038082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-1005154337 : Int) * (739738161710086879801866295684757631161516145391486358533247689350931888897707257968146914185250263532149007663 : Int) * (((315 * 2 ^ 396 : Nat) : Int) : Int) = (-743551021487301163879643607801658517755844301035775076156030873646317903117132599703060678646471123819732513982710684431 : Int) * 68719476736 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanH0) = N3.frac (-743551021487301163879643607801658517755844301035775076156030873646317903117132599703060678646471123819732513982710684431) (((315 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G038082F00AtanDown) = N3.frac (1005154337) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1005154337) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1005154337 : Int) * (1063635956786437833401054385085998530272521186752619682363519893992358968056376394660595091628485712309406081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1069118294953032571023953275542059540679050462788782619839254432032199861602711193597520799351284806470333808211323297 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G038082F00AtanDown) * q11EdgeS004G038082F00AtanP6) = N3.frac (1069118294953032571023953275542059540679050462788782619839254432032199861602711193597520799351284806470333808211323297) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1069118294953032571023953275542059540679050462788782619839254432032199861602711193597520799351284806470333808211323297 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (1069118294953032571023953275542059540679050462788782619839254432032199861602711193597520799351284806470333808211323297 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G038082F00AtanDown) * q11EdgeS004G038082F00AtanP6) / (13 : Rat)) = N3.frac (1069118294953032571023953275542059540679050462788782619839254432032199861602711193597520799351284806470333808211323297) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-743551021487301163879643607801658517755844301035775076156030873646317903117132599703060678646471123819732513982710684431 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (1069118294953032571023953275542059540679050462788782619839254432032199861602711193597520799351284806470333808211323297 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanH0) - (((-q11EdgeS004G038082F00AtanDown) * q11EdgeS004G038082F00AtanP6) / (13 : Rat))) = N3.frac (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-743551021487301163879643607801658517755844301035775076156030873646317903117132599703060678646471123819732513982710684431 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (1069118294953032571023953275542059540679050462788782619839254432032199861602711193597520799351284806470333808211323297 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-45647165488276539094959938359743954704623058831346009341990859710524483646201298847626291832961054851515260164672904025621697823243825830332133 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanH0) + (((-q11EdgeS004G038082F00AtanDown) * q11EdgeS004G038082F00AtanP6) / (13 : Rat))) = N3.frac (-45647165488276539094959938359743954704623058831346009341990859710524483646201298847626291832961054851515260164672904025621697823243825830332133) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16082469391 : Int) * 68719476736 - (-1005154337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G038082F00AtanUp - q11EdgeS004G038082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-45647165488276539094959938359743954704623058831346009341990859710524483646201298847626291832961054851515260164672904025621697823243825830332133 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 468 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanH0) + (((-q11EdgeS004G038082F00AtanDown) * q11EdgeS004G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F00AtanUp - q11EdgeS004G038082F00AtanDown)) = N3.frac (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G038082F00AtanSeries.lo = N3.frac (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b2299514b43a3f0a
  have hBridge53 : q11EdgeS004G038082F00AtanSeries.hi = N3.frac (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_baa6679ff5bc7d66
  have hInt54 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanH0) - (((-q11EdgeS004G038082F00AtanDown) * q11EdgeS004G038082F00AtanP6) / (13 : Rat))) = q11EdgeS004G038082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G038082F00AtanDown * q11EdgeS004G038082F00AtanH0) + (((-q11EdgeS004G038082F00AtanDown) * q11EdgeS004G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F00AtanUp - q11EdgeS004G038082F00AtanDown)) = q11EdgeS004G038082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b79fd4c705deeb00 : q11EdgeS004G038082F00AtanShifted.lo = N3.frac (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54c4fa8763e783c8 : q11EdgeS004G038082F00AtanShifted.hi = N3.frac (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanShifted_exact : atanS q11EdgeS004G038082F00AtanReduced = q11EdgeS004G038082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082F00AtanReduced q11EdgeS004G038082F00AtanRatio q11EdgeS004G038082F00AtanIndex q11EdgeS004G038082F00AtanSeries q11EdgeS004G038082F00AtanShifted
    q11EdgeS004G038082F00AtanIndex_exact q11EdgeS004G038082F00AtanRatio_exact q11EdgeS004G038082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082F00AtanSeries.lo = N3.frac (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b2299514b43a3f0a
  have hBridge9 : q11EdgeS004G038082F00AtanSeries.hi = N3.frac (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_baa6679ff5bc7d66
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (-45647165488276539094960611904269775115142803921909600839501487512316040579251797577918472118873864559567226602776495335049774133542998964009243 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G038082F00AtanSeries.lo) = N3.frac (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (-45647165485438018495603754147250553183606576889952956886074867491693705175547080283760282601373881053266147271595699773399960916583913536259813 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) = (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G038082F00AtanSeries.hi) = N3.frac (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082F00AtanShifted.lo = N3.frac (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b79fd4c705deeb00
  have hBridge21 : q11EdgeS004G038082F00AtanShifted.hi = N3.frac (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_54c4fa8763e783c8
  have hInt22 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G038082F00AtanSeries.lo) = q11EdgeS004G038082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) = (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G038082F00AtanSeries.hi) = q11EdgeS004G038082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9b157559b2f5b1b2 : q11EdgeS004G038082F00AtanPositive.lo = N3.frac (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f87559e7063d398 : q11EdgeS004G038082F00AtanPositive.hi = N3.frac (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F00AtanPositive_exact : atanP q11EdgeS004G038082F00AtanMagnitude = q11EdgeS004G038082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082F00AtanMagnitude q11EdgeS004G038082F00AtanReduced q11EdgeS004G038082F00AtanShifted q11EdgeS004G038082F00AtanPositive
    q11EdgeS004G038082F00AtanReduced_exact q11EdgeS004G038082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F00AtanMagnitude = N3.frac (610103592168811695981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (610103592168811695981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316125728398811695980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082F00AtanShifted.lo = N3.frac (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b79fd4c705deeb00
  have hBridge24 : q11EdgeS004G038082F00AtanShifted.hi = N3.frac (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_54c4fa8763e783c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) - (26729406714737002509452153813995281137232287838738162962755707582961958442771459201951821811242004263504589349650317281650629581104641153774001391667848291951 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) = (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F00AtanShifted.hi) = N3.frac (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) - (133647033573414310127743457576895022250661584188999821477393516346564487868789175384271164909262391738734138330918260612367573688112294567537811186006015164373 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F00AtanShifted.lo) = N3.frac (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082F00AtanPositive.lo = N3.frac (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b157559b2f5b1b2
  have hBridge46 : q11EdgeS004G038082F00AtanPositive.hi = N3.frac (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f87559e7063d398
  have hInt47 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) = (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F00AtanShifted.hi) = q11EdgeS004G038082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F00AtanShifted.lo) = q11EdgeS004G038082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082F00AtanValue_exact : atanI q11EdgeS004G038082F00AtanArgument = q11EdgeS004G038082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082F00AtanArgument q11EdgeS004G038082F00AtanMagnitude q11EdgeS004G038082F00AtanPositive q11EdgeS004G038082F00AtanValue
    q11EdgeS004G038082F00AtanMagnitude_exact q11EdgeS004G038082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F00AtanArgument = N3.frac (610103592168811695981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (610103592168811695981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610103592168811695981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F00AtanPositive.lo = N3.frac (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b157559b2f5b1b2
  have hBridge10 : q11EdgeS004G038082F00AtanPositive.hi = N3.frac (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f87559e7063d398
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1233404211499 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) ≤ (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5637689458495646413908034454547742413904725691671366712215017315599454949482118393067061904568093009912991941062031674059648887126898776004602766816492650496 rfl
  have hInt13 : (66777100785691301377140774643631076023233802100037843329947220514822511183808789829813043699848524335139873748906908518730271048356730314822551001315882424721 : Int) * 1099511627776 < ((1233404211499 : Int)+1) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53890402061314557922081585411479828949658501748619982424839029997294902747005171527347985148889143009513458578491168298696834986256641550395397233183507349503 rfl
  have hBridge14 : (rdn q11EdgeS004G038082F00AtanPositive.lo) = N3.frac (1233404211499) 1099511627776 := root129_rdn_cert (1233404211499 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1233404211501 : Int)-1) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) < (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28188449256103722492367424152027539639867741253149482301338980962236104757577736257188361696581917407768037716557473945040615765749036534489910985456533635071 rfl
  have hInt17 : (333885503928727209306709386999232018660068606001530899270210204828365143992538420957375521588602433502498553338204299290022590722183392774763862875747226927147 : Int) * 1099511627776 ≤ (1233404211501 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269452008342947299187580675178110317177948395948307263383931255602235683724858713344886873570704262689364214881208525918741803601168665097510089014543466364928 rfl
  have hBridge18 : (rup q11EdgeS004G038082F00AtanPositive.hi) = N3.frac (1233404211501) 1099511627776 := root129_rup_cert (1233404211501 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082F00AtanValue.lo = N3.frac (1233404211499) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082F00AtanValue.hi = N3.frac (1233404211501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1233404211499 : Int) * 1099511627776 = (1233404211499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082F00AtanPositive.lo) = q11EdgeS004G038082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1233404211501 : Int) * 1099511627776 = (1233404211501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082F00AtanPositive.hi) = q11EdgeS004G038082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082F00 : EV := ⟨⟨((246580219425 : Rat) / 274877906944), ((493160438999 : Rat) / 549755813888)⟩, ⟨((1923475571567 : Rat) / 2199023255552), ((15027152905 : Rat) / 17179869184)⟩, ⟨((1233404211499 : Rat) / 1099511627776), ((1233404211501 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082F00AtU_exact : edge q11EdgeS004G038082F00U q11EdgeS004G038082Y = q11EdgeS004G038082F00 := by
  refine q11Edge082_exact q11EdgeS004G038082F00U q11EdgeS004G038082Y q11EdgeS004G038082F00LogArgument q11EdgeS004G038082F00AtanArgument q11EdgeS004G038082F00LogValue q11EdgeS004G038082F00AtanValue q11EdgeS004G038082F00
    q11EdgeS004G038082F00LogArgument_exact q11EdgeS004G038082F00AtanArgument_exact q11EdgeS004G038082F00LogValue_exact q11EdgeS004G038082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F00U = N3.frac (610103592168811695981) (282400206314498845000) := rfl
  have hBridge5 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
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
  have hInt17 : 0 < (282400206314498845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282400206314498844999 rfl
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (610103592168811695981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610103592168811695981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082F00LogValue.lo = N3.frac (1923475571567) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082F00LogValue.hi = N3.frac (15027152905) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1923475571567 : Int) * (2199023255552 : Int) = (1923475571567 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.lo) = N3.frac (1923475571567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (15027152905 : Int) * (17179869184 : Int) = (15027152905 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.hi) = N3.frac (15027152905) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082F00AtanValue.lo = N3.frac (1233404211499) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082F00AtanValue.hi = N3.frac (1233404211501) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1923475571567 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-275547683985 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.lo) - (1 : Rat)) = N3.frac (-275547683985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (124200924211653143542248767488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (610103592168811695981 : Int) * (-275547683985 : Int) * (124200924211653143542248767488000 : Int) = (-33622526362609009195428896512857 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.lo) - (1 : Rat))) = N3.frac (-33622526362609009195428896512857) (124200924211653143542248767488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (1233404211499 : Int) * (485159860201770091961909248 : Int) = (566552398845933264830046875 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.lo) = N3.frac (566552398845933264830046875) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (124200924211653143542248767488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (124200924211653143542248767488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-33622526362609009195428896512857 : Int) * 485159860201770091961909248 + (566552398845933264830046875 : Int) * 124200924211653143542248767488000) * (124200924211653143542248767488000 : Int) = (111414887741949906601063103487143 : Int) * 124200924211653143542248767488000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.lo)) = N3.frac (111414887741949906601063103487143) (124200924211653143542248767488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((15027152905 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-2152716279 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.hi) - (1 : Rat)) = N3.frac (-2152716279) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4851598602017700919619092480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (610103592168811695981 : Int) * (-2152716279 : Int) * (4851598602017700919619092480000 : Int) = (-1313379934738177854023897574699 : Int) * 282400206314498845000 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.hi) - (1 : Rat))) = N3.frac (-1313379934738177854023897574699) (4851598602017700919619092480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (1233404211501 : Int) * (485159860201770091961909248 : Int) = (566552398846851945654328125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.hi) = N3.frac (566552398846851945654328125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4851598602017700919619092480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4851598602017700919619092480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1313379934738177854023897574699 : Int) * 485159860201770091961909248 + (566552398846851945654328125 : Int) * 4851598602017700919619092480000) * (4851598602017700919619092480000 : Int) = (4352144053730341602519383675301 : Int) * 4851598602017700919619092480000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.hi)) = N3.frac (4352144053730341602519383675301) (4851598602017700919619092480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (124200924211653143542248767488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (986320877700 : Int) * 124200924211653143542248767488000 ≤ (111414887741949906601063103487143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42741740631168986735557600083968 rfl
  have hInt80 : (111414887741949906601063103487143 : Int) * 1099511627776 < ((986320877700 : Int)+1) * 124200924211653143542248767488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81459183580484156806691167404031 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.lo))) = N3.frac (986320877700) 1099511627776 := root129_rdn_cert (986320877700 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4851598602017700919619092480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((986320877998 : Int)-1) * 4851598602017700919619092480000 < (4352144053730341602519383675301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570553572562309744543794200575 rfl
  have hInt84 : (4352144053730341602519383675301 : Int) * 1099511627776 ≤ (986320877998 : Int) * 4851598602017700919619092480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3281045029455391175075298279424 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.hi))) = N3.frac (986320877998) 1099511627776 := root129_rup_cert (986320877998 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082F00.g.lo = N3.frac (246580219425) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (986320877700 : Int) * 274877906944 = (246580219425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.lo))) = q11EdgeS004G038082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082F00.g.hi = N3.frac (493160438999) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (986320877998 : Int) * 549755813888 = (493160438999 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F00AtanValue.hi))) = q11EdgeS004G038082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082F00.l.lo = N3.frac (1923475571567) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1923475571567 : Int) * 2199023255552 = (1923475571567 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.lo) = q11EdgeS004G038082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082F00.l.hi = N3.frac (15027152905) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (15027152905 : Int) * 17179869184 = (15027152905 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F00LogValue.hi) = q11EdgeS004G038082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082F00.a.lo = N3.frac (1233404211499) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1233404211499 : Int) * 1099511627776 = (1233404211499 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082F00AtanValue.lo = q11EdgeS004G038082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082F00.a.hi = N3.frac (1233404211501) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1233404211501 : Int) * 1099511627776 = (1233404211501 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082F00AtanValue.hi = q11EdgeS004G038082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082F00_exact : edge (q11EdgeS004G038082X + frequencyEdge 0) q11EdgeS004G038082Y = q11EdgeS004G038082F00 := by
  rw [q11EdgeS004G038082F00U_exact]
  exact q11EdgeS004G038082F00AtU_exact

end Li2Lean.P0.Q11Data
end
