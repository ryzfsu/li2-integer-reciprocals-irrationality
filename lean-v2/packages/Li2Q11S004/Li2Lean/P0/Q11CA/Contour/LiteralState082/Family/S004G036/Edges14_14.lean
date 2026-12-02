/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082E0U : Rat := ((5605035939744992 : Rat) / 3264803286055625)
def q11EdgeS004G036082E0LogArgument : Rat := ((42426708031810198441652489080064 : Rat) / 10658940496639607161570594140625)
def q11EdgeS004G036082E0AtanArgument : Rat := ((350314746234062 : Rat) / 207385888671875)
theorem q11EdgeS004G036082E0U_exact : q11EdgeS004G036082X = q11EdgeS004G036082E0U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : q11EdgeS004G036082E0U = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5605035939744992 : Int) * 3264803286055625 = (5605035939744992 : Int) * 3264803286055625 := rfl
  have hBridge6 : q11EdgeS004G036082X = q11EdgeS004G036082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G036082E0LogArgument_exact : q11EdgeS004G036082E0U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082E0LogArgument := by
  have hBridge1 : q11EdgeS004G036082E0U = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hInt2 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5605035939744992 : Int) * (5605035939744992 : Int) * (10658940496639607161570594140625 : Int) = (31416427885833025590089989080064 : Int) * 3264803286055625 * 3264803286055625 := rfl
  have hBridge6 : (q11EdgeS004G036082E0U * q11EdgeS004G036082E0U) = N3.frac (31416427885833025590089989080064) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0U ^ 2) = (q11EdgeS004G036082E0U * q11EdgeS004G036082E0U) := pow_two q11EdgeS004G036082E0U
  have hBridge8 : (q11EdgeS004G036082E0U ^ 2) = N3.frac (31416427885833025590089989080064) (10658940496639607161570594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((31416427885833025590089989080064 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 10658940496639607161570594140625) * (10658940496639607161570594140625 : Int) = (42426708031810198441652489080064 : Int) * 10658940496639607161570594140625 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082E0U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (42426708031810198441652489080064) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082E0LogArgument = N3.frac (42426708031810198441652489080064) (10658940496639607161570594140625) := rfl
  have hInt23 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42426708031810198441652489080064 : Int) * 10658940496639607161570594140625 = (42426708031810198441652489080064 : Int) * 10658940496639607161570594140625 := rfl
  have hBridge26 : ((q11EdgeS004G036082E0U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082E0AtanArgument_exact : q11EdgeS004G036082E0U / q11EdgeS004G036082Y = q11EdgeS004G036082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G036082E0U = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207385888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5605035939744992 : Int) * 5223685257689 * (207385888671875 : Int) = (350314746234062 : Int) * 3264803286055625 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082E0U / q11EdgeS004G036082Y) = N3.frac (350314746234062) (207385888671875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082E0AtanArgument = N3.frac (350314746234062) (207385888671875) := rfl
  have hInt10 : (207385888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (207385888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350314746234062 : Int) * 207385888671875 = (350314746234062 : Int) * 207385888671875 := rfl
  have hBridge13 : (q11EdgeS004G036082E0U / q11EdgeS004G036082Y) = q11EdgeS004G036082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082E0LogK : Int := 2
def q11EdgeS004G036082E0LogDown : Rat := ((1094120443395 : Rat) / 1099511627776)
def q11EdgeS004G036082E0LogUp : Rat := ((273530110849 : Rat) / 274877906944)
def q11EdgeS004G036082E0LogY : Rat := ((-5391184381 : Rat) / 2193632071171)
theorem q11EdgeS004G036082E0LogK_exact : logRed q11EdgeS004G036082E0LogArgument = q11EdgeS004G036082E0LogK := by
  have hBridge1 : q11EdgeS004G036082E0LogArgument = N3.frac (42426708031810198441652489080064) (10658940496639607161570594140625) := rfl
  have hInt2 : (10658940496639607161570594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3865516764612873417334709365459 : Int) * 42426708031810198441652489080064 + (-15386252622012649568816790536143 : Int) * 10658940496639607161570594140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082E0LogArgument.num = (42426708031810198441652489080064 : Int) ∧ q11EdgeS004G036082E0LogArgument.den = (10658940496639607161570594140625 : Nat) := N3.canonical hInt2 (3865516764612873417334709365459) (-15386252622012649568816790536143) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 105 ≤ 42426708031810198441652489080064 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (42426708031810198441652489080064 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 42426708031810198441652489080064 = 105 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 103 ≤ 10658940496639607161570594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10658940496639607161570594140625 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10658940496639607161570594140625 = 103 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42426708031810198441652489080064 : Int) * 1 * (10658940496639607161570594140625 : Int) = (10606677007952549610413122270016 : Int) * 10658940496639607161570594140625 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082E0LogArgument / pow2z (2 : Int)) = N3.frac (10606677007952549610413122270016) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (10606677007952549610413122270016 : Int) * 3 ≤ (4 : Int) * 10658940496639607161570594140625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10815730962700779815043009752452 rfl
  have hBridge42 : (q11EdgeS004G036082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt45 : (2 : Int) * 10658940496639607161570594140625 ≤ (10606677007952549610413122270016 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10502150030578434508098178528798 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (105 : Int) - 103 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G036082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42426708031810198441652489080064 : Int) - (Nat.log2 10658940496639607161570594140625 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G036082E0LogDown_exact : rdn (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK) = q11EdgeS004G036082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G036082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogArgument = N3.frac (42426708031810198441652489080064) (10658940496639607161570594140625) := rfl
  have hInt10 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42426708031810198441652489080064 : Int) * 1 * (10658940496639607161570594140625 : Int) = (10606677007952549610413122270016 : Int) * 10658940496639607161570594140625 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK) = N3.frac (10606677007952549610413122270016) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10658940496639607161570594140625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1094120443395 : Int) * 10658940496639607161570594140625 ≤ (10606677007952549610413122270016 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3932623978490841201594375142541 rfl
  have hInt18 : (10606677007952549610413122270016 : Int) * 1099511627776 < ((1094120443395 : Int)+1) * 10658940496639607161570594140625 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6726316518148765959976218998083 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK)) = N3.frac (1094120443395) 1099511627776 := root129_rdn_cert (1094120443395 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082E0LogDown = N3.frac (1094120443395) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1094120443395 : Int) * 1099511627776 = (1094120443395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK)) = q11EdgeS004G036082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082E0LogUp_exact : rup (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK) = q11EdgeS004G036082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G036082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogArgument = N3.frac (42426708031810198441652489080064) (10658940496639607161570594140625) := rfl
  have hInt10 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42426708031810198441652489080064 : Int) * 1 * (10658940496639607161570594140625 : Int) = (10606677007952549610413122270016 : Int) * 10658940496639607161570594140625 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK) = N3.frac (10606677007952549610413122270016) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10658940496639607161570594140625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1094120443396 : Int)-1) * 10658940496639607161570594140625 < (10606677007952549610413122270016 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3932623978490841201594375142540 rfl
  have hInt18 : (10606677007952549610413122270016 : Int) * 1099511627776 ≤ (1094120443396 : Int) * 10658940496639607161570594140625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6726316518148765959976218998084 rfl
  have hBridge19 : (rup (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK)) = N3.frac (1094120443396) 1099511627776 := root129_rup_cert (1094120443396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082E0LogUp = N3.frac (273530110849) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1094120443396 : Int) * 274877906944 = (273530110849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082E0LogArgument / pow2z q11EdgeS004G036082E0LogK)) = q11EdgeS004G036082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082E0LogY_exact : logCoordinate q11EdgeS004G036082E0LogDown = q11EdgeS004G036082E0LogY := by
  have hBridge1 : q11EdgeS004G036082E0LogDown = N3.frac (1094120443395) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1094120443395 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-5391184381 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082E0LogDown - (1 : Rat)) = N3.frac (-5391184381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1094120443395 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2193632071171 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082E0LogDown + (1 : Rat)) = N3.frac (2193632071171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5391184381 : Int) * 1099511627776 * (2193632071171 : Int) = (-5391184381 : Int) * 1099511627776 * (2193632071171 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082E0LogDown - (1 : Rat)) / (q11EdgeS004G036082E0LogDown + (1 : Rat))) = N3.frac (-5391184381) (2193632071171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082E0LogDown = ((q11EdgeS004G036082E0LogDown - (1 : Rat)) / (q11EdgeS004G036082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082E0LogDown = N3.frac (-5391184381) (2193632071171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt23 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5391184381 : Int) * 2193632071171 = (-5391184381 : Int) * 2193632071171 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082E0LogDown = q11EdgeS004G036082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082E0LogH0 : Rat := ((812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748 : Rat) / 812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315)
def q11EdgeS004G036082E0LogH1 : Rat := ((56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953 : Rat) / 168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715)
def q11EdgeS004G036082E0LogH2 : Rat := ((7019806559841687832604822692119868413361812795095741989270388378187478523168 : Rat) / 35098881370549445341934221086887728551603699799284611283103689763556174714115)
def q11EdgeS004G036082E0LogH3 : Rat := ((208400951454956232967987985018848449358845747610429 : Rat) / 1458799806972634403447070143720412560050709364485103)
def q11EdgeS004G036082E0LogH4 : Rat := ((4812045444017359340691100 : Rat) / 43308194973029740883801169)
def q11EdgeS004G036082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082E0LogP1 : Rat := ((29064869029938353161 : Rat) / 4812021663669971209311241)
def q11EdgeS004G036082E0LogP2 : Rat := ((844766611727469626296706807992758691921 : Rat) / 23155552491629117515032859424133532699217608960081)
def q11EdgeS004G036082E0LogP3 : Rat := ((24553030930723689550311088462689185318255450598383295512281 : Rat) / 111425020223966493148997527259961043020964126346935273914614888138273570521)
def q11EdgeS004G036082E0LogP4 : Rat := ((713630628289509423153423038481611202802119382011289956280323032878694990670241 : Rat) / 536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561)
def q11EdgeS004G036082E0LogP5 : Rat := ((20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801 : Rat) / 2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201)
def q11EdgeS004G036082E0LogP6 : Rat := ((602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961 : Rat) / 12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441)
theorem q11EdgeS004G036082E0LogH6_exact : hsum (q11EdgeS004G036082E0LogY ^ 2) 6 0 = q11EdgeS004G036082E0LogH6 := by
  have hBridge1 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt2 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge6 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge8 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082E0LogH5_exact : hsum (q11EdgeS004G036082E0LogY ^ 2) 5 1 = q11EdgeS004G036082E0LogH5 := by
  have hBridge1 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt2 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge6 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge8 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29064869029938353161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4812021663669971209311241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH6)) = q11EdgeS004G036082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 5 0 q11EdgeS004G036082E0LogH6 q11EdgeS004G036082E0LogH5 q11EdgeS004G036082E0LogH6_exact hBridge32
theorem q11EdgeS004G036082E0LogH4_exact : hsum (q11EdgeS004G036082E0LogY ^ 2) 4 2 = q11EdgeS004G036082E0LogH4 := by
  have hBridge1 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt2 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge6 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge8 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogH4 = N3.frac (4812045444017359340691100) (43308194973029740883801169) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29064869029938353161 : Int) * (1 : Int) * (4812021663669971209311241 : Int) = (2642260820903486651 : Int) * 4812021663669971209311241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH5) = N3.frac (2642260820903486651) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43308194973029740883801169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4812021663669971209311241 + (2642260820903486651 : Int) * 9) * (43308194973029740883801169 : Int) = (4812045444017359340691100 : Int) * 9 * 4812021663669971209311241 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH5)) = N3.frac (4812045444017359340691100) (43308194973029740883801169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43308194973029740883801169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43308194973029740883801169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4812045444017359340691100 : Int) * 43308194973029740883801169 = (4812045444017359340691100 : Int) * 43308194973029740883801169 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH5)) = q11EdgeS004G036082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 4 1 q11EdgeS004G036082E0LogH5 q11EdgeS004G036082E0LogH4 q11EdgeS004G036082E0LogH5_exact hBridge32
theorem q11EdgeS004G036082E0LogH3_exact : hsum (q11EdgeS004G036082E0LogY ^ 2) 3 3 = q11EdgeS004G036082E0LogH3 := by
  have hBridge1 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt2 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge6 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge8 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogH3 = N3.frac (208400951454956232967987985018848449358845747610429) (1458799806972634403447070143720412560050709364485103) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E0LogH4 = N3.frac (4812045444017359340691100) (43308194973029740883801169) := rfl
  have hInt19 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43308194973029740883801169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208399972424662057635295734817201794292958480640729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29064869029938353161 : Int) * (4812045444017359340691100 : Int) * (208399972424662057635295734817201794292958480640729 : Int) = (139861470596476098892885949522152269609567100 : Int) * 4812021663669971209311241 * 43308194973029740883801169 := rfl
  have hBridge23 : ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH4) = N3.frac (139861470596476098892885949522152269609567100) (208399972424662057635295734817201794292958480640729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208399972424662057635295734817201794292958480640729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1458799806972634403447070143720412560050709364485103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 208399972424662057635295734817201794292958480640729 + (139861470596476098892885949522152269609567100 : Int) * 7) * (1458799806972634403447070143720412560050709364485103 : Int) = (208400951454956232967987985018848449358845747610429 : Int) * 7 * 208399972424662057635295734817201794292958480640729 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH4)) = N3.frac (208400951454956232967987985018848449358845747610429) (1458799806972634403447070143720412560050709364485103) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1458799806972634403447070143720412560050709364485103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1458799806972634403447070143720412560050709364485103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208400951454956232967987985018848449358845747610429 : Int) * 1458799806972634403447070143720412560050709364485103 = (208400951454956232967987985018848449358845747610429 : Int) * 1458799806972634403447070143720412560050709364485103 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH4)) = q11EdgeS004G036082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 3 2 q11EdgeS004G036082E0LogH4 q11EdgeS004G036082E0LogH3 q11EdgeS004G036082E0LogH4_exact hBridge32
theorem q11EdgeS004G036082E0LogH2_exact : hsum (q11EdgeS004G036082E0LogY ^ 2) 2 4 = q11EdgeS004G036082E0LogH2 := by
  have hBridge1 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt2 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge6 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge8 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogH2 = N3.frac (7019806559841687832604822692119868413361812795095741989270388378187478523168) (35098881370549445341934221086887728551603699799284611283103689763556174714115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E0LogH3 = N3.frac (208400951454956232967987985018848449358845747610429) (1458799806972634403447070143720412560050709364485103) := rfl
  have hInt19 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1458799806972634403447070143720412560050709364485103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7019776274109889068386844217377545710320739959856922256620737952711234942823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29064869029938353161 : Int) * (208400951454956232967987985018848449358845747610429 : Int) * (7019776274109889068386844217377545710320739959856922256620737952711234942823 : Int) = (6057146359752843595694948464540608214567047763946529930085095248716069 : Int) * 4812021663669971209311241 * 1458799806972634403447070143720412560050709364485103 := rfl
  have hBridge23 : ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH3) = N3.frac (6057146359752843595694948464540608214567047763946529930085095248716069) (7019776274109889068386844217377545710320739959856922256620737952711234942823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7019776274109889068386844217377545710320739959856922256620737952711234942823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35098881370549445341934221086887728551603699799284611283103689763556174714115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7019776274109889068386844217377545710320739959856922256620737952711234942823 + (6057146359752843595694948464540608214567047763946529930085095248716069 : Int) * 5) * (35098881370549445341934221086887728551603699799284611283103689763556174714115 : Int) = (7019806559841687832604822692119868413361812795095741989270388378187478523168 : Int) * 5 * 7019776274109889068386844217377545710320739959856922256620737952711234942823 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH3)) = N3.frac (7019806559841687832604822692119868413361812795095741989270388378187478523168) (35098881370549445341934221086887728551603699799284611283103689763556174714115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35098881370549445341934221086887728551603699799284611283103689763556174714115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35098881370549445341934221086887728551603699799284611283103689763556174714115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7019806559841687832604822692119868413361812795095741989270388378187478523168 : Int) * 35098881370549445341934221086887728551603699799284611283103689763556174714115 = (7019806559841687832604822692119868413361812795095741989270388378187478523168 : Int) * 35098881370549445341934221086887728551603699799284611283103689763556174714115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH3)) = q11EdgeS004G036082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 2 3 q11EdgeS004G036082E0LogH3 q11EdgeS004G036082E0LogH2 q11EdgeS004G036082E0LogH3_exact hBridge32
theorem q11EdgeS004G036082E0LogH1_exact : hsum (q11EdgeS004G036082E0LogY ^ 2) 1 5 = q11EdgeS004G036082E0LogH1 := by
  have hBridge1 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt2 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge6 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge8 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogH1 = N3.frac (56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953) (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E0LogH2 = N3.frac (7019806559841687832604822692119868413361812795095741989270388378187478523168) (35098881370549445341934221086887728551603699799284611283103689763556174714115) := rfl
  have hInt19 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35098881370549445341934221086887728551603699799284611283103689763556174714115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29064869029938353161 : Int) * (7019806559841687832604822692119868413361812795095741989270388378187478523168 : Int) * (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) = (204029758277300765503998030897531140040070330796056266106688096273255080701998146086706304534048 : Int) * 4812021663669971209311241 * 35098881370549445341934221086887728551603699799284611283103689763556174714115 := rfl
  have hBridge23 : ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH2) = N3.frac (204029758277300765503998030897531140040070330796056266106688096273255080701998146086706304534048) (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 + (204029758277300765503998030897531140040070330796056266106688096273255080701998146086706304534048 : Int) * 3) * (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) = (56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953 : Int) * 3 * 168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH2)) = N3.frac (56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953) (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953 : Int) * 168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 = (56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953 : Int) * 168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH2)) = q11EdgeS004G036082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 1 4 q11EdgeS004G036082E0LogH2 q11EdgeS004G036082E0LogH1 q11EdgeS004G036082E0LogH2_exact hBridge32
theorem q11EdgeS004G036082E0LogH0_exact : hsum (q11EdgeS004G036082E0LogY ^ 2) 0 6 = q11EdgeS004G036082E0LogH0 := by
  have hBridge1 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt2 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge6 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge8 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082E0LogH0 = N3.frac (812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748) (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082E0LogH1 = N3.frac (56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953) (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715) := rfl
  have hInt19 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29064869029938353161 : Int) * (56299063204980377699205742003964705350108383828794820910385652189139214136863815962004367802714822953 : Int) * (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) = (1636324898560976062262099377027021774938246522736490842332220429779767669596657443199198638846319894189352101136502904433 : Int) * 4812021663669971209311241 * 168896577525666301195320714017801423456905031275392074562358636503128822645349341891574843289230866715 := rfl
  have hBridge23 : ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH1) = N3.frac (1636324898560976062262099377027021774938246522736490842332220429779767669596657443199198638846319894189352101136502904433) (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 + (1636324898560976062262099377027021774938246522736490842332220429779767669596657443199198638846319894189352101136502904433 : Int) * 1) * (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) = (812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748 : Int) * 1 * 812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH1)) = N3.frac (812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748) (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748 : Int) * 812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 = (812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748 : Int) * 812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082E0LogY ^ 2) * q11EdgeS004G036082E0LogH1)) = q11EdgeS004G036082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 0 5 q11EdgeS004G036082E0LogH1 q11EdgeS004G036082E0LogH0 q11EdgeS004G036082E0LogH1_exact hBridge32
theorem q11EdgeS004G036082E0LogP0_exact : (q11EdgeS004G036082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082E0LogP0 := by
  have hBridge1 : q11EdgeS004G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082E0LogP1_exact : (q11EdgeS004G036082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082E0LogP1 := by
  have hBridge1 : q11EdgeS004G036082E0LogP1 = N3.frac (29064869029938353161) (4812021663669971209311241) := rfl
  have hBridge2 : q11EdgeS004G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt4 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge8 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge10 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29064869029938353161 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 1 * 4812021663669971209311241 := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogP0 * (q11EdgeS004G036082E0LogY ^ 2)) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29064869029938353161 : Int) * 4812021663669971209311241 = (29064869029938353161 : Int) * 4812021663669971209311241 := rfl
  have hBridge19 : (q11EdgeS004G036082E0LogP0 * (q11EdgeS004G036082E0LogY ^ 2)) = q11EdgeS004G036082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 0 q11EdgeS004G036082E0LogP0 q11EdgeS004G036082E0LogP1 q11EdgeS004G036082E0LogP0_exact hBridge19
theorem q11EdgeS004G036082E0LogP2_exact : (q11EdgeS004G036082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082E0LogP2 := by
  have hBridge1 : q11EdgeS004G036082E0LogP2 = N3.frac (844766611727469626296706807992758691921) (23155552491629117515032859424133532699217608960081) := rfl
  have hBridge2 : q11EdgeS004G036082E0LogP1 = N3.frac (29064869029938353161) (4812021663669971209311241) := rfl
  have hBridge3 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt4 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge8 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge10 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge9.trans hBridge8
  have hInt11 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23155552491629117515032859424133532699217608960081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29064869029938353161 : Int) * (29064869029938353161 : Int) * (23155552491629117515032859424133532699217608960081 : Int) = (844766611727469626296706807992758691921 : Int) * 4812021663669971209311241 * 4812021663669971209311241 := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogP1 * (q11EdgeS004G036082E0LogY ^ 2)) = N3.frac (844766611727469626296706807992758691921) (23155552491629117515032859424133532699217608960081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23155552491629117515032859424133532699217608960081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23155552491629117515032859424133532699217608960081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (844766611727469626296706807992758691921 : Int) * 23155552491629117515032859424133532699217608960081 = (844766611727469626296706807992758691921 : Int) * 23155552491629117515032859424133532699217608960081 := rfl
  have hBridge19 : (q11EdgeS004G036082E0LogP1 * (q11EdgeS004G036082E0LogY ^ 2)) = q11EdgeS004G036082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 1 q11EdgeS004G036082E0LogP1 q11EdgeS004G036082E0LogP2 q11EdgeS004G036082E0LogP1_exact hBridge19
theorem q11EdgeS004G036082E0LogP3_exact : (q11EdgeS004G036082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082E0LogP3 := by
  have hBridge1 : q11EdgeS004G036082E0LogP3 = N3.frac (24553030930723689550311088462689185318255450598383295512281) (111425020223966493148997527259961043020964126346935273914614888138273570521) := rfl
  have hBridge2 : q11EdgeS004G036082E0LogP2 = N3.frac (844766611727469626296706807992758691921) (23155552491629117515032859424133532699217608960081) := rfl
  have hBridge3 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt4 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge8 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge10 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge9.trans hBridge8
  have hInt11 : (23155552491629117515032859424133532699217608960081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111425020223966493148997527259961043020964126346935273914614888138273570521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (844766611727469626296706807992758691921 : Int) * (29064869029938353161 : Int) * (111425020223966493148997527259961043020964126346935273914614888138273570521 : Int) = (24553030930723689550311088462689185318255450598383295512281 : Int) * 23155552491629117515032859424133532699217608960081 * 4812021663669971209311241 := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogP2 * (q11EdgeS004G036082E0LogY ^ 2)) = N3.frac (24553030930723689550311088462689185318255450598383295512281) (111425020223966493148997527259961043020964126346935273914614888138273570521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111425020223966493148997527259961043020964126346935273914614888138273570521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111425020223966493148997527259961043020964126346935273914614888138273570521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24553030930723689550311088462689185318255450598383295512281 : Int) * 111425020223966493148997527259961043020964126346935273914614888138273570521 = (24553030930723689550311088462689185318255450598383295512281 : Int) * 111425020223966493148997527259961043020964126346935273914614888138273570521 := rfl
  have hBridge19 : (q11EdgeS004G036082E0LogP2 * (q11EdgeS004G036082E0LogY ^ 2)) = q11EdgeS004G036082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 2 q11EdgeS004G036082E0LogP2 q11EdgeS004G036082E0LogP3 q11EdgeS004G036082E0LogP2_exact hBridge19
theorem q11EdgeS004G036082E0LogP4_exact : (q11EdgeS004G036082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082E0LogP4 := by
  have hBridge1 : q11EdgeS004G036082E0LogP4 = N3.frac (713630628289509423153423038481611202802119382011289956280323032878694990670241) (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561) := rfl
  have hBridge2 : q11EdgeS004G036082E0LogP3 = N3.frac (24553030930723689550311088462689185318255450598383295512281) (111425020223966493148997527259961043020964126346935273914614888138273570521) := rfl
  have hBridge3 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt4 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge8 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge10 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge9.trans hBridge8
  have hInt11 : (111425020223966493148997527259961043020964126346935273914614888138273570521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24553030930723689550311088462689185318255450598383295512281 : Int) * (29064869029938353161 : Int) * (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 : Int) = (713630628289509423153423038481611202802119382011289956280323032878694990670241 : Int) * 111425020223966493148997527259961043020964126346935273914614888138273570521 * 4812021663669971209311241 := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogP3 * (q11EdgeS004G036082E0LogY ^ 2)) = N3.frac (713630628289509423153423038481611202802119382011289956280323032878694990670241) (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (713630628289509423153423038481611202802119382011289956280323032878694990670241 : Int) * 536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 = (713630628289509423153423038481611202802119382011289956280323032878694990670241 : Int) * 536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 := rfl
  have hBridge19 : (q11EdgeS004G036082E0LogP3 * (q11EdgeS004G036082E0LogY ^ 2)) = q11EdgeS004G036082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 3 q11EdgeS004G036082E0LogP3 q11EdgeS004G036082E0LogP4 q11EdgeS004G036082E0LogP3_exact hBridge19
theorem q11EdgeS004G036082E0LogP5_exact : (q11EdgeS004G036082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082E0LogP5 := by
  have hBridge1 : q11EdgeS004G036082E0LogP5 = N3.frac (20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801) (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201) := rfl
  have hBridge2 : q11EdgeS004G036082E0LogP4 = N3.frac (713630628289509423153423038481611202802119382011289956280323032878694990670241) (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561) := rfl
  have hBridge3 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt4 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge8 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge10 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge9.trans hBridge8
  have hInt11 : (536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (713630628289509423153423038481611202802119382011289956280323032878694990670241 : Int) * (29064869029938353161 : Int) * (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 : Int) = (20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801 : Int) * 536179611192591432366097504818417217323508035794895474801138528581361341731267752036745534251526561 * 4812021663669971209311241 := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogP4 * (q11EdgeS004G036082E0LogY ^ 2)) = N3.frac (20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801) (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801 : Int) * 2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 = (20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801 : Int) * 2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 := rfl
  have hBridge19 : (q11EdgeS004G036082E0LogP4 * (q11EdgeS004G036082E0LogY ^ 2)) = q11EdgeS004G036082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 4 q11EdgeS004G036082E0LogP4 q11EdgeS004G036082E0LogP5 q11EdgeS004G036082E0LogP4_exact hBridge19
theorem q11EdgeS004G036082E0LogP6_exact : (q11EdgeS004G036082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082E0LogP6 := by
  have hBridge1 : q11EdgeS004G036082E0LogP6 = N3.frac (602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961) (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441) := rfl
  have hBridge2 : q11EdgeS004G036082E0LogP5 = N3.frac (20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801) (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201) := rfl
  have hBridge3 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hInt4 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge8 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge10 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge9.trans hBridge8
  have hInt11 : (2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20741580746987211234457457976854557730472202154302941958240385428594523668271761966916275150981801 : Int) * (29064869029938353161 : Int) * (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 : Int) = (602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961 : Int) * 2580107904676892140172592032109019957049034409453451865563456578447442311484323217013882977133406426771405819994761627372201 * 4812021663669971209311241 := rfl
  have hBridge15 : (q11EdgeS004G036082E0LogP5 * (q11EdgeS004G036082E0LogY ^ 2)) = N3.frac (602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961) (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961 : Int) * 12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 = (602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961 : Int) * 12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 := rfl
  have hBridge19 : (q11EdgeS004G036082E0LogP5 * (q11EdgeS004G036082E0LogY ^ 2)) = q11EdgeS004G036082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0LogY ^ 2) 5 q11EdgeS004G036082E0LogP5 q11EdgeS004G036082E0LogP6 q11EdgeS004G036082E0LogP5_exact hBridge19
def q11EdgeS004G036082E0LogPositive : QI := ⟨((759421162327 : Rat) / 549755813888), ((94927645291 : Rat) / 68719476736)⟩
theorem q11EdgeS004G036082E0LogPositive_exact : logPos q11EdgeS004G036082E0LogArgument q11EdgeS004G036082E0LogK = q11EdgeS004G036082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082E0LogArgument q11EdgeS004G036082E0LogK q11EdgeS004G036082E0LogDown q11EdgeS004G036082E0LogUp q11EdgeS004G036082E0LogY q11EdgeS004G036082E0LogH0 q11EdgeS004G036082E0LogP6 q11EdgeS004G036082E0LogPositive
    q11EdgeS004G036082E0LogDown_exact q11EdgeS004G036082E0LogUp_exact q11EdgeS004G036082E0LogY_exact q11EdgeS004G036082E0LogH0_exact q11EdgeS004G036082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E0LogDown = N3.frac (1094120443395) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082E0LogUp = N3.frac (273530110849) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G036082E0LogY = N3.frac (-5391184381) (2193632071171) := rfl
  have hBridge7 : q11EdgeS004G036082E0LogH0 = N3.frac (812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748) (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315) := rfl
  have hBridge8 : q11EdgeS004G036082E0LogP6 = N3.frac (602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961) (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1094120443395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1094120443394 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2193632071171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193632071170 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5391184381 : Int) * 1 < (0 : Int) * 2193632071171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5391184380 rfl
  have hBridge16 : q11EdgeS004G036082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082E0LogY) = N3.frac (5391184381) (2193632071171) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5391184381) (2193632071171))
  have hInt18 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5391184381 : Int) * (812735626298119585130428752213718313492220777224360074143331154431374107885231410016816336995661870752887022650451049125147748 : Int) * (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 : Int) = (-4381607614380675157025367336767917345632922219175650564441528875081123026798668518253267183356644742360205227170704918648560253334923988 : Int) * 2193632071171 * 812733989973221024154366490114341286470445838977837337652488822210944328117561813359373137797023024432992833298349912622243315 := rfl
  have hBridge22 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0) = N3.frac (-4381607614380675157025367336767917345632922219175650564441528875081123026798668518253267183356644742360205227170704918648560253334923988) (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4381607614380675157025367336767917345632922219175650564441528875081123026798668518253267183356644742360205227170704918648560253334923988 : Int) * (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 : Int) = (-8763215228761350314050734673535834691265844438351301128883057750162246053597337036506534366713289484720410454341409837297120506669847976 : Int) * 1 * 1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) = N3.frac (-8763215228761350314050734673535834691265844438351301128883057750162246053597337036506534366713289484720410454341409837297120506669847976) (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27235116046110991862925662482971125329794213929159228994940976327869091986334798592155062121440445620491951352970308897512541315866655930370524920693957920467411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5391184381 : Int) * (602851327885074208725535618857976901630500177023672233719766765118694257629739415418897091520508711037810754221822961 : Int) * (27235116046110991862925662482971125329794213929159228994940976327869091986334798592155062121440445620491951352970308897512541315866655930370524920693957920467411 : Int) = (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141 : Int) * 2193632071171 * 12415535131911342007074814963243365150034587768617335503255145450876507591976629062480122060431138156968633564497458770962450915968613600625960211441 := rfl
  have hBridge32 : ((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) = N3.frac (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141) (27235116046110991862925662482971125329794213929159228994940976327869091986334798592155062121440445620491951352970308897512541315866655930370524920693957920467411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2193632071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5391184381 : Int) * (-5391184381 : Int) * (4812021663669971209311241 : Int) = (29064869029938353161 : Int) * 2193632071171 * 2193632071171 := rfl
  have hBridge37 : (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) = N3.frac (29064869029938353161) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082E0LogY ^ 2) = (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogY) := pow_two q11EdgeS004G036082E0LogY
  have hBridge39 : (q11EdgeS004G036082E0LogY ^ 2) = N3.frac (29064869029938353161) (4812021663669971209311241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4812021663669971209311241 - (29064869029938353161 : Int) * 1) * (4812021663669971209311241 : Int) = (4811992598800941270958080 : Int) * 1 * 4812021663669971209311241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2)) = N3.frac (4811992598800941270958080) (4812021663669971209311241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27235116046110991862925662482971125329794213929159228994940976327869091986334798592155062121440445620491951352970308897512541315866655930370524920693957920467411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4812021663669971209311241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27234951544548816502213870717611610408334239442777296423698858211090033120237140228947556895526360289036413849803111303120116124527055497937416800716143124807680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4811992598800941270958080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141 : Int) * 4812021663669971209311241 * (27234951544548816502213870717611610408334239442777296423698858211090033120237140228947556895526360289036413849803111303120116124527055497937416800716143124807680 : Int) = (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141 : Int) * 27235116046110991862925662482971125329794213929159228994940976327869091986334798592155062121440445620491951352970308897512541315866655930370524920693957920467411 * (4811992598800941270958080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))) = N3.frac (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141) (27234951544548816502213870717611610408334239442777296423698858211090033120237140228947556895526360289036413849803111303120116124527055497937416800716143124807680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27234951544548816502213870717611610408334239442777296423698858211090033120237140228947556895526360289036413849803111303120116124527055497937416800716143124807680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141 : Int) * (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 : Int) = (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141 : Int) * 1 * 27234951544548816502213870717611610408334239442777296423698858211090033120237140228947556895526360289036413849803111303120116124527055497937416800716143124807680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2)))) = N3.frac (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141) (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G036082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G036082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((273530110849 : Int) * 1099511627776 - (1094120443395 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G036082E0LogUp - q11EdgeS004G036082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1094120443395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1094120443395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1094120443395 : Int) = (1 : Int) * 1099511627776 * (1094120443395 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082E0LogUp - q11EdgeS004G036082E0LogDown) / q11EdgeS004G036082E0LogDown) = N3.frac (1) (1094120443395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8763215228761350314050734673535834691265844438351301128883057750162246053597337036506534366713289484720410454341409837297120506669847976 : Int) * 13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 - (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141 : Int) * 1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865) * (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 : Int) = (-66934169559522722480476870379906030725303297838852447055731271648419655872691824457888110919742187078848431107317443945557043537881875603781607810065606989357 : Int) * 1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 * 13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) = N3.frac (-66934169559522722480476870379906030725303297838852447055731271648419655872691824457888110919742187078848431107317443945557043537881875603781607810065606989357) (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1298663689830246758566564117317753334442817661417832204041426573328496604930741321036699147011106504871197407236247601657872968889572882553931083713347584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-66934169559522722480476870379906030725303297838852447055731271648419655872691824457888110919742187078848431107317443945557043537881875603781607810065606989357 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840) * (1298663689830246758566564117317753334442817661417832204041426573328496604930741321036699147011106504871197407236247601657872968889572882553931083713347584000000000000000000000 : Int) = (1793946810362931936067192124405904728274583081311547790279056203687597867981405501638186337377278044611210489399048711485514065990968606697111860053200610754601423602074968931 : Int) * 13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) + ((q11EdgeS004G036082E0LogK : Rat) * L2.lo)) = N3.frac (1793946810362931936067192124405904728274583081311547790279056203687597867981405501638186337377278044611210489399048711485514065990968606697111860053200610754601423602074968931) (1298663689830246758566564117317753334442817661417832204041426573328496604930741321036699147011106504871197407236247601657872968889572882553931083713347584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2723495154454881650221387071761161040833423944277729642369885821109003312023714022894755689552636028903641384980311130312011612452705549793741680071614312480768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8763215228761350314050734673535834691265844438351301128883057750162246053597337036506534366713289484720410454341409837297120506669847976 : Int) * 13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 + (3250082662959121837107041544246294129329125987587756813693388115070800092847841217506428572051694104121487638594521756690372141 : Int) * 1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865) * (2723495154454881650221387071761161040833423944277729642369885821109003312023714022894755689552636028903641384980311130312011612452705549793741680071614312480768 : Int) = (-13386833911904544496095374075979906111995475919035646594528555812032199524143329788852144828702409095732547084976486217682588029934726525700883753310445249015 : Int) * 1782839345736027582041904782532920172850520746036732080560965518109520193952302132218140233611904801284920606814458854202218478807758971865 * 13617475772274408251106935358805805204167119721388648211849429105545016560118570114473778447763180144518206924901555651560058062263527748968708400358071562403840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) = N3.frac (-13386833911904544496095374075979906111995475919035646594528555812032199524143329788852144828702409095732547084976486217682588029934726525700883753310445249015) (2723495154454881650221387071761161040833423944277729642369885821109003312023714022894755689552636028903641384980311130312011612452705549793741680071614312480768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2723495154454881650221387071761161040833423944277729642369885821109003312023714022894755689552636028903641384980311130312011612452705549793741680071614312480768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1094120443395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1513052863586045361234103928756200578240791080154294245761047678393890728902063346052642049751464460502022991655728405728895340251503083218745377817563506933760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13386833911904544496095374075979906111995475919035646594528555812032199524143329788852144828702409095732547084976486217682588029934726525700883753310445249015 : Int) * 1094120443395 + (1 : Int) * 2723495154454881650221387071761161040833423944277729642369885821109003312023714022894755689552636028903641384980311130312011612452705549793741680071614312480768) * (1513052863586045361234103928756200578240791080154294245761047678393890728902063346052642049751464460502022991655728405728895340251503083218745377817563506933760 : Int) = (-7437129949675186031450997215728569982299870853391907122248417997453383253079411960512328115912115852638672644448853632214142321535901263834314164936875694587 : Int) * 2723495154454881650221387071761161040833423944277729642369885821109003312023714022894755689552636028903641384980311130312011612452705549793741680071614312480768 * 1094120443395 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) + ((q11EdgeS004G036082E0LogUp - q11EdgeS004G036082E0LogDown) / q11EdgeS004G036082E0LogDown)) = N3.frac (-7437129949675186031450997215728569982299870853391907122248417997453383253079411960512328115912115852638672644448853632214142321535901263834314164936875694587) (1513052863586045361234103928756200578240791080154294245761047678393890728902063346052642049751464460502022991655728405728895340251503083218745377817563506933760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1513052863586045361234103928756200578240791080154294245761047678393890728902063346052642049751464460502022991655728405728895340251503083218745377817563506933760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (144295965536694084285173790813083703826979740157536911560158508147610733881193480115188794112345167207910823026249733517541440987730320283770120412594176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7437129949675186031450997215728569982299870853391907122248417997453383253079411960512328115912115852638672644448853632214142321535901263834314164936875694587 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1513052863586045361234103928756200578240791080154294245761047678393890728902063346052642049751464460502022991655728405728895340251503083218745377817563506933760) * (144295965536694084285173790813083703826979740157536911560158508147610733881193480115188794112345167207910823026249733517541440987730320283770120412594176000000000000000000000 : Int) = (199327423373790987080050291881490890512882980999091596081631407499243235303914584349335521698145731965133819956501570155790224595592507816873132431471184809601898620927702261 : Int) * 1513052863586045361234103928756200578240791080154294245761047678393890728902063346052642049751464460502022991655728405728895340251503083218745377817563506933760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) + ((q11EdgeS004G036082E0LogUp - q11EdgeS004G036082E0LogDown) / q11EdgeS004G036082E0LogDown)) + ((q11EdgeS004G036082E0LogK : Rat) * L2.hi)) = N3.frac (199327423373790987080050291881490890512882980999091596081631407499243235303914584349335521698145731965133819956501570155790224595592507816873132431471184809601898620927702261) (144295965536694084285173790813083703826979740157536911560158508147610733881193480115188794112345167207910823026249733517541440987730320283770120412594176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1298663689830246758566564117317753334442817661417832204041426573328496604930741321036699147011106504871197407236247601657872968889572882553931083713347584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1518842324654 : Int) * 1298663689830246758566564117317753334442817661417832204041426573328496604930741321036699147011106504871197407236247601657872968889572882553931083713347584000000000000000000000 ≤ (1793946810362931936067192124405904728274583081311547790279056203687597867981405501638186337377278044611210489399048711485514065990968606697111860053200610754601423602074968931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197272933445043670825751061472712918901525480156165444838567791588527695609048716926593651267945401673812117376993292606677305083788531759390438594647010804354380508436627456 rfl
  have hInt115 : (1793946810362931936067192124405904728274583081311547790279056203687597867981405501638186337377278044611210489399048711485514065990968606697111860053200610754601423602074968931 : Int) * 1099511627776 < ((1518842324654 : Int)+1) * 1298663689830246758566564117317753334442817661417832204041426573328496604930741321036699147011106504871197407236247601657872968889572882553931083713347584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101390756385203087740813055845040415541292181261666759202858781739968909321692604110105495743161103197385289859254309051195663805784350794540645118700573195645619491563372543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) + ((q11EdgeS004G036082E0LogK : Rat) * L2.lo))) = N3.frac (1518842324654) 1099511627776 := root129_rdn_cert (1518842324654 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (144295965536694084285173790813083703826979740157536911560158508147610733881193480115188794112345167207910823026249733517541440987730320283770120412594176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1518842324656 : Int)-1) * 144295965536694084285173790813083703826979740157536911560158508147610733881193480115188794112345167207910823026249733517541440987730320283770120412594176000000000000000000000 < (199327423373790987080050291881490890512882980999091596081631407499243235303914584349335521698145731965133819956501570155790224595592507816873132431471184809601898620927702261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22630221104017253339231403868333488457260912036160837945058205021238778821488062505870478033331506918507573935859306585730592891073003113093165490498907236347492203585601535 rfl
  have hInt119 : (199327423373790987080050291881490890512882980999091596081631407499243235303914584349335521698145731965133819956501570155790224595592507816873132431471184809601898620927702261 : Int) * 1099511627776 ≤ (1518842324656 : Int) * 144295965536694084285173790813083703826979740157536911560158508147610733881193480115188794112345167207910823026249733517541440987730320283770120412594176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121665744432676830945942386944750215369718828121376073615100303126371955059705417609318316079013660289403249090390426931810848096657317170676954922095268763652507796414398464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) + ((q11EdgeS004G036082E0LogUp - q11EdgeS004G036082E0LogDown) / q11EdgeS004G036082E0LogDown)) + ((q11EdgeS004G036082E0LogK : Rat) * L2.hi))) = N3.frac (1518842324656) 1099511627776 := root129_rup_cert (1518842324656 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082E0LogPositive.lo = N3.frac (759421162327) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G036082E0LogPositive.hi = N3.frac (94927645291) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1518842324654 : Int) * 549755813888 = (759421162327 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) + ((q11EdgeS004G036082E0LogK : Rat) * L2.lo))) = q11EdgeS004G036082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1518842324656 : Int) * 68719476736 = (94927645291 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082E0LogY * q11EdgeS004G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082E0LogY) * q11EdgeS004G036082E0LogP6) / ((1 : Rat) - (q11EdgeS004G036082E0LogY ^ 2))))) + ((q11EdgeS004G036082E0LogUp - q11EdgeS004G036082E0LogDown) / q11EdgeS004G036082E0LogDown)) + ((q11EdgeS004G036082E0LogK : Rat) * L2.hi))) = q11EdgeS004G036082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082E0LogValue : QI := ⟨((759421162327 : Rat) / 549755813888), ((94927645291 : Rat) / 68719476736)⟩
theorem q11EdgeS004G036082E0LogValue_exact : logI q11EdgeS004G036082E0LogArgument = q11EdgeS004G036082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082E0LogArgument q11EdgeS004G036082E0LogK q11EdgeS004G036082E0LogPositive q11EdgeS004G036082E0LogValue q11EdgeS004G036082E0LogK_exact q11EdgeS004G036082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E0LogArgument = N3.frac (42426708031810198441652489080064) (10658940496639607161570594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt7 : (0 : Int) * 10658940496639607161570594140625 < (42426708031810198441652489080064 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42426708031810198441652489080063 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082E0LogPositive.lo = N3.frac (759421162327) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082E0LogPositive.hi = N3.frac (94927645291) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G036082E0LogValue.lo = N3.frac (759421162327) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082E0LogValue.hi = N3.frac (94927645291) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (759421162327 : Int) * 549755813888 = (759421162327 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082E0LogPositive.lo = q11EdgeS004G036082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (94927645291 : Int) * 68719476736 = (94927645291 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G036082E0LogPositive.hi = q11EdgeS004G036082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082E0AtanMagnitude : Rat := ((350314746234062 : Rat) / 207385888671875)
def q11EdgeS004G036082E0AtanReduced : Rat := ((207385888671875 : Rat) / 350314746234062)
def q11EdgeS004G036082E0AtanRatio : Rat := ((64457031109688 : Rat) / 908015381139999)
def q11EdgeS004G036082E0AtanDown : Rat := ((78050721021 : Rat) / 1099511627776)
def q11EdgeS004G036082E0AtanUp : Rat := ((39025360511 : Rat) / 549755813888)
def q11EdgeS004G036082E0AtanIndex : Nat := 2
theorem q11EdgeS004G036082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082E0AtanArgument = q11EdgeS004G036082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082E0AtanArgument = N3.frac (350314746234062) (207385888671875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (207385888671875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207385888671874 rfl
  have hInt5 : (0 : Int) * 207385888671875 ≤ (350314746234062 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350314746234062 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082E0AtanMagnitude = N3.frac (350314746234062) (207385888671875) := rfl
  have hInt8 : (207385888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (207385888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (350314746234062 : Int) * 207385888671875 = (350314746234062 : Int) * 207385888671875 := rfl
  have hBridge11 : q11EdgeS004G036082E0AtanArgument = q11EdgeS004G036082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082E0AtanMagnitude = q11EdgeS004G036082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G036082E0AtanMagnitude = N3.frac (350314746234062) (207385888671875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (207385888671875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207385888671874 rfl
  have hInt5 : (1 : Int) * 207385888671875 < (350314746234062 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142928857562186 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (207385888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (350314746234062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (350314746234062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 207385888671875 * (350314746234062 : Int) = (207385888671875 : Int) * 1 * (350314746234062 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082E0AtanMagnitude) = N3.frac (207385888671875) (350314746234062) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082E0AtanReduced = N3.frac (207385888671875) (350314746234062) := rfl
  have hInt14 : (350314746234062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (350314746234062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (207385888671875 : Int) * 350314746234062 = (207385888671875 : Int) * 350314746234062 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082E0AtanMagnitude) = q11EdgeS004G036082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082E0AtanIndex_exact : atIdx q11EdgeS004G036082E0AtanReduced = q11EdgeS004G036082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G036082E0AtanReduced = N3.frac (207385888671875) (350314746234062) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (350314746234062 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350314746234061 rfl
  have hInt12 : (1 : Int) * 350314746234062 ≤ (207385888671875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1308772363140938 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (350314746234062 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350314746234061 rfl
  have hInt24 : (3 : Int) * 350314746234062 ≤ (207385888671875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608142870672814 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (350314746234062 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350314746234061 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (207385888671875 : Int) * 8 < (5 : Int) * 350314746234062 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92486621795309 rfl
  have hBridge37 : q11EdgeS004G036082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G036082E0AtanIndex]
theorem q11EdgeS004G036082E0AtanRatio_exact : (q11EdgeS004G036082E0AtanReduced - (q11EdgeS004G036082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082E0AtanReduced * ((q11EdgeS004G036082E0AtanIndex : Rat) / 4)) = q11EdgeS004G036082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G036082E0AtanReduced = N3.frac (207385888671875) (350314746234062) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G036082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (350314746234062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175157373117031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((207385888671875 : Int) * 2 - (1 : Int) * 350314746234062) * (175157373117031 : Int) = (16114257777422 : Int) * 350314746234062 * 2 := rfl
  have hBridge16 : (q11EdgeS004G036082E0AtanReduced - ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (16114257777422) (175157373117031) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (350314746234062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (700629492468124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207385888671875 : Int) * (1 : Int) * (700629492468124 : Int) = (207385888671875 : Int) * 350314746234062 * 2 := rfl
  have hBridge22 : (q11EdgeS004G036082E0AtanReduced * ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (207385888671875) (700629492468124) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (700629492468124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (700629492468124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 700629492468124 + (207385888671875 : Int) * 1) * (700629492468124 : Int) = (908015381139999 : Int) * 1 * 700629492468124 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082E0AtanReduced * ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (908015381139999) (700629492468124) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175157373117031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (700629492468124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908015381139999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (908015381139999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (16114257777422 : Int) * 700629492468124 * (908015381139999 : Int) = (64457031109688 : Int) * 175157373117031 * (908015381139999 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082E0AtanReduced - ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082E0AtanReduced * ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64457031109688) (908015381139999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082E0AtanRatio = N3.frac (64457031109688) (908015381139999) := rfl
  have hInt35 : (908015381139999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908015381139999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (64457031109688 : Int) * 908015381139999 = (64457031109688 : Int) * 908015381139999 := rfl
  have hBridge38 : ((q11EdgeS004G036082E0AtanReduced - ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082E0AtanReduced * ((q11EdgeS004G036082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082E0AtanDown_exact : rdn q11EdgeS004G036082E0AtanRatio = q11EdgeS004G036082E0AtanDown := by
  have hBridge1 : q11EdgeS004G036082E0AtanRatio = N3.frac (64457031109688) (908015381139999) := rfl
  have hInt2 : 0 < (908015381139999 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78050721021 : Int) * 908015381139999 ≤ (64457031109688 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 886277590274909 rfl
  have hInt4 : (64457031109688 : Int) * 1099511627776 < ((78050721021 : Int)+1) * 908015381139999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21737790865089 rfl
  have hBridge5 : (rdn q11EdgeS004G036082E0AtanRatio) = N3.frac (78050721021) 1099511627776 := root129_rdn_cert (78050721021 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78050721021 : Int) * 1099511627776 = (78050721021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082E0AtanRatio) = q11EdgeS004G036082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082E0AtanUp_exact : rup q11EdgeS004G036082E0AtanRatio = q11EdgeS004G036082E0AtanUp := by
  have hBridge1 : q11EdgeS004G036082E0AtanRatio = N3.frac (64457031109688) (908015381139999) := rfl
  have hInt2 : 0 < (908015381139999 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78050721022 : Int)-1) * 908015381139999 < (64457031109688 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886277590274908 rfl
  have hInt4 : (64457031109688 : Int) * 1099511627776 ≤ (78050721022 : Int) * 908015381139999 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21737790865090 rfl
  have hBridge5 : (rup q11EdgeS004G036082E0AtanRatio) = N3.frac (78050721022) 1099511627776 := root129_rup_cert (78050721022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082E0AtanUp = N3.frac (39025360511) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78050721022 : Int) * 549755813888 = (39025360511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082E0AtanRatio) = q11EdgeS004G036082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082E0AtanH0 : Rat := ((141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G036082E0AtanH1 : Rat := ((117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G036082E0AtanH2 : Rat := ((19365635912626032083412641365880592718849121316306418895903532928462390211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G036082E0AtanH3 : Rat := ((16013768918245188805547764972128373473436800704055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G036082E0AtanH4 : Rat := ((13243356780293839180225967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G036082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082E0AtanP1 : Rat := ((6091915051897971282441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082E0AtanP2 : Rat := ((37111428999541062143542552263070734194918481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082E0AtanP3 : Rat := ((226079672919747066056709201763830899202168156111663911049021692121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082E0AtanP4 : Rat := ((1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082E0AtanP5 : Rat := ((8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082E0AtanP6 : Rat := ((51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082E0AtanH6_exact : hsum (-q11EdgeS004G036082E0AtanDown ^ 2) 6 0 = q11EdgeS004G036082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge8 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (-6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082E0AtanH5_exact : hsum (-q11EdgeS004G036082E0AtanDown ^ 2) 5 1 = q11EdgeS004G036082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge8 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (-6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6091915051897971282441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH6)) = q11EdgeS004G036082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E0AtanDown ^ 2) 5 0 q11EdgeS004G036082E0AtanH6 q11EdgeS004G036082E0AtanH5 q11EdgeS004G036082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_16f38cab3cce4870 : q11EdgeS004G036082E0AtanH4 = N3.frac (13243356780293839180225967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanH4_exact : hsum (-q11EdgeS004G036082E0AtanDown ^ 2) 4 2 = q11EdgeS004G036082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge8 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (-6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E0AtanH4 = N3.frac (13243356780293839180225967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16f38cab3cce4870
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6091915051897971282441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6091915051897971282441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH5) = N3.frac (-6091915051897971282441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6091915051897971282441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243356780293839180225967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH5)) = N3.frac (13243356780293839180225967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243356780293839180225967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243356780293839180225967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH5)) = q11EdgeS004G036082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E0AtanDown ^ 2) 4 1 q11EdgeS004G036082E0AtanH5 q11EdgeS004G036082E0AtanH4 q11EdgeS004G036082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4bdd34b90cbe7d05 : q11EdgeS004G036082E0AtanH3 = N3.frac (16013768918245188805547764972128373473436800704055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanH3_exact : hsum (-q11EdgeS004G036082E0AtanDown ^ 2) 3 3 = q11EdgeS004G036082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge8 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (-6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E0AtanH3 = N3.frac (16013768918245188805547764972128373473436800704055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bdd34b90cbe7d05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E0AtanH4 = N3.frac (13243356780293839180225967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16f38cab3cce4870
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6091915051897971282441 : Int) * (13243356780293839180225967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8964156056391899241824026821534248968351038383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH4) = N3.frac (-8964156056391899241824026821534248968351038383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8964156056391899241824026821534248968351038383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16013768918245188805547764972128373473436800704055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH4)) = N3.frac (16013768918245188805547764972128373473436800704055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16013768918245188805547764972128373473436800704055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16013768918245188805547764972128373473436800704055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH4)) = q11EdgeS004G036082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E0AtanDown ^ 2) 3 2 q11EdgeS004G036082E0AtanH4 q11EdgeS004G036082E0AtanH3 q11EdgeS004G036082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a34d4087def4077 : q11EdgeS004G036082E0AtanH2 = N3.frac (19365635912626032083412641365880592718849121316306418895903532928462390211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanH2_exact : hsum (-q11EdgeS004G036082E0AtanDown ^ 2) 2 4 = q11EdgeS004G036082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge8 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (-6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E0AtanH2 = N3.frac (19365635912626032083412641365880592718849121316306418895903532928462390211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a34d4087def4077
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E0AtanH3 = N3.frac (16013768918245188805547764972128373473436800704055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bdd34b90cbe7d05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6091915051897971282441 : Int) * (16013768918245188805547764972128373473436800704055 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-13936359987239108400726228458302191050640309865077928686827057151285465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH3) = N3.frac (-13936359987239108400726228458302191050640309865077928686827057151285465) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-13936359987239108400726228458302191050640309865077928686827057151285465 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19365635912626032083412641365880592718849121316306418895903532928462390211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH3)) = N3.frac (19365635912626032083412641365880592718849121316306418895903532928462390211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19365635912626032083412641365880592718849121316306418895903532928462390211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19365635912626032083412641365880592718849121316306418895903532928462390211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH3)) = q11EdgeS004G036082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E0AtanDown ^ 2) 2 3 q11EdgeS004G036082E0AtanH3 q11EdgeS004G036082E0AtanH2 q11EdgeS004G036082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d6ef0be55af3188a : q11EdgeS004G036082E0AtanH1 = N3.frac (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanH1_exact : hsum (-q11EdgeS004G036082E0AtanDown ^ 2) 1 5 = q11EdgeS004G036082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge8 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (-6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E0AtanH1 = N3.frac (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6ef0be55af3188a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E0AtanH2 = N3.frac (19365635912626032083412641365880592718849121316306418895903532928462390211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a34d4087def4077
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6091915051897971282441 : Int) * (19365635912626032083412641365880592718849121316306418895903532928462390211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-117973808905702430699096640834456441303868975289950157421855199472248791959020010609007834585051 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH2) = N3.frac (-117973808905702430699096640834456441303868975289950157421855199472248791959020010609007834585051) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-117973808905702430699096640834456441303868975289950157421855199472248791959020010609007834585051 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH2)) = N3.frac (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH2)) = q11EdgeS004G036082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E0AtanDown ^ 2) 1 4 q11EdgeS004G036082E0AtanH2 q11EdgeS004G036082E0AtanH1 q11EdgeS004G036082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_71b46311cf7fa1c3 : q11EdgeS004G036082E0AtanH0 = N3.frac (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanH0_exact : hsum (-q11EdgeS004G036082E0AtanDown ^ 2) 0 6 = q11EdgeS004G036082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge8 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (-6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082E0AtanH0 = N3.frac (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71b46311cf7fa1c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082E0AtanH1 = N3.frac (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6ef0be55af3188a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6091915051897971282441 : Int) * (117125365548932947239628903916821996979237141803746051874821722831805338542058170219435891277756527 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-237839259115532237662410153999136044424270365091008688624474145133583152738678617890394539710711110006352917229182747469 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH1) = N3.frac (-237839259115532237662410153999136044424270365091008688624474145133583152738678617890394539710711110006352917229182747469) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-237839259115532237662410153999136044424270365091008688624474145133583152738678617890394539710711110006352917229182747469 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH1)) = N3.frac (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082E0AtanDown ^ 2)) * q11EdgeS004G036082E0AtanH1)) = q11EdgeS004G036082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082E0AtanDown ^ 2) 0 5 q11EdgeS004G036082E0AtanH1 q11EdgeS004G036082E0AtanH0 q11EdgeS004G036082E0AtanH1_exact hBridge33
theorem q11EdgeS004G036082E0AtanP0_exact : (q11EdgeS004G036082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da2084a8e6e57524 : q11EdgeS004G036082E0AtanP1 = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanP1_exact : (q11EdgeS004G036082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G036082E0AtanP1 = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da2084a8e6e57524
  have hBridge2 : q11EdgeS004G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge10 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6091915051897971282441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0AtanP0 * (q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6091915051897971282441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6091915051897971282441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E0AtanP0 * (q11EdgeS004G036082E0AtanDown ^ 2)) = q11EdgeS004G036082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0AtanDown ^ 2) 0 q11EdgeS004G036082E0AtanP0 q11EdgeS004G036082E0AtanP1 q11EdgeS004G036082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_baec04cfd8e7a0fa : q11EdgeS004G036082E0AtanP2 = N3.frac (37111428999541062143542552263070734194918481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanP2_exact : (q11EdgeS004G036082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G036082E0AtanP2 = N3.frac (37111428999541062143542552263070734194918481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baec04cfd8e7a0fa
  have hBridge2 : q11EdgeS004G036082E0AtanP1 = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da2084a8e6e57524
  have hBridge3 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge10 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6091915051897971282441 : Int) * (6091915051897971282441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (37111428999541062143542552263070734194918481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0AtanP1 * (q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (37111428999541062143542552263070734194918481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37111428999541062143542552263070734194918481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (37111428999541062143542552263070734194918481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E0AtanP1 * (q11EdgeS004G036082E0AtanDown ^ 2)) = q11EdgeS004G036082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0AtanDown ^ 2) 1 q11EdgeS004G036082E0AtanP1 q11EdgeS004G036082E0AtanP2 q11EdgeS004G036082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_86ebf8deab5d8ba7 : q11EdgeS004G036082E0AtanP3 = N3.frac (226079672919747066056709201763830899202168156111663911049021692121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanP3_exact : (q11EdgeS004G036082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G036082E0AtanP3 = N3.frac (226079672919747066056709201763830899202168156111663911049021692121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86ebf8deab5d8ba7
  have hBridge2 : q11EdgeS004G036082E0AtanP2 = N3.frac (37111428999541062143542552263070734194918481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baec04cfd8e7a0fa
  have hBridge3 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge10 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37111428999541062143542552263070734194918481 : Int) * (6091915051897971282441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (226079672919747066056709201763830899202168156111663911049021692121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0AtanP2 * (q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (226079672919747066056709201763830899202168156111663911049021692121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226079672919747066056709201763830899202168156111663911049021692121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (226079672919747066056709201763830899202168156111663911049021692121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E0AtanP2 * (q11EdgeS004G036082E0AtanDown ^ 2)) = q11EdgeS004G036082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0AtanDown ^ 2) 2 q11EdgeS004G036082E0AtanP2 q11EdgeS004G036082E0AtanP3 q11EdgeS004G036082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8696f019bfe56c6f : q11EdgeS004G036082E0AtanP4 = N3.frac (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanP4_exact : (q11EdgeS004G036082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G036082E0AtanP4 = N3.frac (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8696f019bfe56c6f
  have hBridge2 : q11EdgeS004G036082E0AtanP3 = N3.frac (226079672919747066056709201763830899202168156111663911049021692121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86ebf8deab5d8ba7
  have hBridge3 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge10 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226079672919747066056709201763830899202168156111663911049021692121 : Int) * (6091915051897971282441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0AtanP3 * (q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E0AtanP3 * (q11EdgeS004G036082E0AtanDown ^ 2)) = q11EdgeS004G036082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0AtanDown ^ 2) 3 q11EdgeS004G036082E0AtanP3 q11EdgeS004G036082E0AtanP4 q11EdgeS004G036082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c0b0b7d7f4459d82 : q11EdgeS004G036082E0AtanP5 = N3.frac (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanP5_exact : (q11EdgeS004G036082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G036082E0AtanP5 = N3.frac (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0b0b7d7f4459d82
  have hBridge2 : q11EdgeS004G036082E0AtanP4 = N3.frac (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8696f019bfe56c6f
  have hBridge3 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge10 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1377258162387977320649545097535567505008624733815196159244383579260475771663322235347361 : Int) * (6091915051897971282441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0AtanP4 * (q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E0AtanP4 * (q11EdgeS004G036082E0AtanDown ^ 2)) = q11EdgeS004G036082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0AtanDown ^ 2) 4 q11EdgeS004G036082E0AtanP4 q11EdgeS004G036082E0AtanP5 q11EdgeS004G036082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92dea02e4eeb9392 : q11EdgeS004G036082E0AtanP6 = N3.frac (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanP6_exact : (q11EdgeS004G036082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G036082E0AtanP6 = N3.frac (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92dea02e4eeb9392
  have hBridge2 : q11EdgeS004G036082E0AtanP5 = N3.frac (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0b0b7d7f4459d82
  have hBridge3 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78050721021 : Int) * (78050721021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6091915051897971282441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082E0AtanDown ^ 2) = (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanDown) := pow_two q11EdgeS004G036082E0AtanDown
  have hBridge10 : (q11EdgeS004G036082E0AtanDown ^ 2) = N3.frac (6091915051897971282441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8390139729800659419443483901603881773945836881822983578007997067524800583011683229239875244387911578274988201 : Int) * (6091915051897971282441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082E0AtanP5 * (q11EdgeS004G036082E0AtanDown ^ 2)) = N3.frac (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082E0AtanP5 * (q11EdgeS004G036082E0AtanDown ^ 2)) = q11EdgeS004G036082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082E0AtanDown ^ 2) 5 q11EdgeS004G036082E0AtanP5 q11EdgeS004G036082E0AtanP6 q11EdgeS004G036082E0AtanP5_exact hBridge19
def q11EdgeS004G036082E0AtanSeries : QI := ⟨((13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521 : Rat) / (55 * 2 ^ 520)), ((13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS004G036082E0AtanShifted : QI := ⟨((9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177 : Rat) / (5245208740234375 * 2 ^ 520)), ((1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS004G036082E0AtanPositive : QI := ⟨((3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629 : Rat) / (1049041748046875 * 2 ^ 520)), ((18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS004G036082E0AtanValue : QI := ⟨((284850718767 : Rat) / 274877906944), ((569701437535 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0fcee7a23f74c609 : q11EdgeS004G036082E0AtanSeries.lo = N3.frac (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe61bec67831a225 : q11EdgeS004G036082E0AtanSeries.hi = N3.frac (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanSeries_exact : atser q11EdgeS004G036082E0AtanRatio = q11EdgeS004G036082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082E0AtanRatio q11EdgeS004G036082E0AtanDown q11EdgeS004G036082E0AtanUp q11EdgeS004G036082E0AtanH0 q11EdgeS004G036082E0AtanP6 q11EdgeS004G036082E0AtanSeries
    q11EdgeS004G036082E0AtanDown_exact q11EdgeS004G036082E0AtanUp_exact q11EdgeS004G036082E0AtanH0_exact q11EdgeS004G036082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E0AtanDown = N3.frac (78050721021) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082E0AtanUp = N3.frac (39025360511) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G036082E0AtanH0 = N3.frac (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71b46311cf7fa1c3
  have hBridge7 : q11EdgeS004G036082E0AtanP6 = N3.frac (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92dea02e4eeb9392
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78050721021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78050721021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (78050721021 : Int) * (141785904035664440193413144306166517043709548240516284517061790464602036058187587086740099890696869618968321541271929388211 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (11066492040597923255906228608035017431749815612674477931848651522171411492166181882592293664902453963908107034454440098177667967283431 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanH0) = N3.frac (11066492040597923255906228608035017431749815612674477931848651522171411492166181882592293664902453963908107034454440098177667967283431) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78050721021 : Int) * (51112018507499814880060964988222022188369399332502231182236331059510919878301460426150464958095604788968426486540616760406113478641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3989329897349056847412782953767765604632891898194475263864774886416484156124390559058341713413756504830046234078328890151734361784276533212461 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanP6) = N3.frac (3989329897349056847412782953767765604632891898194475263864774886416484156124390559058341713413756504830046234078328890151734361784276533212461) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3989329897349056847412782953767765604632891898194475263864774886416484156124390559058341713413756504830046234078328890151734361784276533212461 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (306871530565312065185598688751366584971760915245728866451136529724344935086491581466026285647212038833080479544486837703979566291098194862497 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanP6) / (13 : Rat)) = N3.frac (306871530565312065185598688751366584971760915245728866451136529724344935086491581466026285647212038833080479544486837703979566291098194862497) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((11066492040597923255906228608035017431749815612674477931848651522171411492166181882592293664902453963908107034454440098177667967283431 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (306871530565312065185598688751366584971760915245728866451136529724344935086491581466026285647212038833080479544486837703979566291098194862497 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanH0) - ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanP6) / (13 : Rat))) = N3.frac (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((11066492040597923255906228608035017431749815612674477931848651522171411492166181882592293664902453963908107034454440098177667967283431 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (306871530565312065185598688751366584971760915245728866451136529724344935086491581466026285647212038833080479544486837703979566291098194862497 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (13378567960438631369584932219487863601259873188473380475561671832803702215149359024652406742091103436019038975545652002209346052972578404429522084281055607191 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanH0) + ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanP6) / (13 : Rat))) = N3.frac (13378567960438631369584932219487863601259873188473380475561671832803702215149359024652406742091103436019038975545652002209346052972578404429522084281055607191) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39025360511 : Int) * 1099511627776 - (78050721021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G036082E0AtanUp - q11EdgeS004G036082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((13378567960438631369584932219487863601259873188473380475561671832803702215149359024652406742091103436019038975545652002209346052972578404429522084281055607191 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanH0) + ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G036082E0AtanUp - q11EdgeS004G036082E0AtanDown)) = N3.frac (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082E0AtanSeries.lo = N3.frac (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fcee7a23f74c609
  have hBridge52 : q11EdgeS004G036082E0AtanSeries.hi = N3.frac (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe61bec67831a225
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanH0) - ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanP6) / (13 : Rat))) = q11EdgeS004G036082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanH0) + ((q11EdgeS004G036082E0AtanDown * q11EdgeS004G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G036082E0AtanUp - q11EdgeS004G036082E0AtanDown)) = q11EdgeS004G036082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_340bd4ead5e564ec : q11EdgeS004G036082E0AtanShifted.lo = N3.frac (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_487c13f006b391bf : q11EdgeS004G036082E0AtanShifted.hi = N3.frac (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanShifted_exact : atanS q11EdgeS004G036082E0AtanReduced = q11EdgeS004G036082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082E0AtanReduced q11EdgeS004G036082E0AtanRatio q11EdgeS004G036082E0AtanIndex q11EdgeS004G036082E0AtanSeries q11EdgeS004G036082E0AtanShifted
    q11EdgeS004G036082E0AtanIndex_exact q11EdgeS004G036082E0AtanRatio_exact q11EdgeS004G036082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082E0AtanSeries.lo = N3.frac (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fcee7a23f74c609
  have hBridge9 : q11EdgeS004G036082E0AtanSeries.hi = N3.frac (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe61bec67831a225
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((463647609000806116214 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (13378567960438597613716570035160693185404110538149033581860994802628392590131089346709547228017142173127617782221380363356596159420430966677230063479620732521 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G036082E0AtanSeries.lo) = N3.frac (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt18 : ((463647609000806116215 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (13378567960610327539852311792213851448898497335289553373408245246100955847928754470287493851197720271687531033959442483421023417231828043091882939972901566871 : Int) * 1000000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G036082E0AtanSeries.hi) = N3.frac (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082E0AtanShifted.lo = N3.frac (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_340bd4ead5e564ec
  have hBridge21 : q11EdgeS004G036082E0AtanShifted.hi = N3.frac (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_487c13f006b391bf
  have hInt22 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G036082E0AtanSeries.lo) = q11EdgeS004G036082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt27 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt28 : (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G036082E0AtanSeries.hi) = q11EdgeS004G036082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_29b1964f76fe0ab6 : q11EdgeS004G036082E0AtanPositive.lo = N3.frac (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7e3f108fa9737af : q11EdgeS004G036082E0AtanPositive.hi = N3.frac (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082E0AtanPositive_exact : atanP q11EdgeS004G036082E0AtanMagnitude = q11EdgeS004G036082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082E0AtanMagnitude q11EdgeS004G036082E0AtanReduced q11EdgeS004G036082E0AtanShifted q11EdgeS004G036082E0AtanPositive
    q11EdgeS004G036082E0AtanReduced_exact q11EdgeS004G036082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E0AtanMagnitude = N3.frac (350314746234062) (207385888671875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (207385888671875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207385888671874 rfl
  have hInt7 : (1 : Int) * 207385888671875 < (350314746234062 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142928857562186 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082E0AtanShifted.lo = N3.frac (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_340bd4ead5e564ec
  have hBridge24 : q11EdgeS004G036082E0AtanShifted.hi = N3.frac (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_487c13f006b391bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) - (1924645634631007820625855022284865826712387687047644728280240365957183902768526544007633136704454145705999337602688458766774455113499826707890480465430386050275866876411899 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629 : Int) * 100000000000000000000 * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082E0AtanShifted.hi) = N3.frac (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt42 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt43 : ((314159265358979323847 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (9623228173138661661119871530500604956138805627590970785621348017165136265269709739853081430142066180648557131714590124765888371074676219414899319750088079652581938124849177 : Int) * 200000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303 : Int) * 200000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082E0AtanShifted.lo) = N3.frac (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082E0AtanPositive.lo = N3.frac (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29b1964f76fe0ab6
  have hBridge46 : q11EdgeS004G036082E0AtanPositive.hi = N3.frac (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e3f108fa9737af
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082E0AtanShifted.hi) = q11EdgeS004G036082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt52 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt53 : (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082E0AtanShifted.lo) = q11EdgeS004G036082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082E0AtanValue_exact : atanI q11EdgeS004G036082E0AtanArgument = q11EdgeS004G036082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082E0AtanArgument q11EdgeS004G036082E0AtanMagnitude q11EdgeS004G036082E0AtanPositive q11EdgeS004G036082E0AtanValue
    q11EdgeS004G036082E0AtanMagnitude_exact q11EdgeS004G036082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E0AtanArgument = N3.frac (350314746234062) (207385888671875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (207385888671875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207385888671874 rfl
  have hInt7 : (0 : Int) * 207385888671875 ≤ (350314746234062 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350314746234062 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082E0AtanPositive.lo = N3.frac (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29b1964f76fe0ab6
  have hBridge10 : q11EdgeS004G036082E0AtanPositive.hi = N3.frac (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7e3f108fa9737af
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1139402875068 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2792414514948754751354501729105872618036899983638187278104798964042247857177038603785411849140641114986634840224054286883373718910351303563744945990982765316338427944239104 rfl
  have hInt13 : (3731367302721982882664247206742093503429109947612166396967081325537960701427981796067728511085506135487328336633661503238165524241746106236457204999432848172797373595418629 : Int) * 1099511627776 < ((1139402875068 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 808315153737001305660006937404486449401406267009183990326821540863499318868103406586185252417853457879340512316261791226765263290122628794916434357330834683661572055760895 rfl
  have hBridge14 : (rdn q11EdgeS004G036082E0AtanPositive.lo) = N3.frac (1139402875068) 1099511627776 := root129_rdn_cert (1139402875068 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((1139402875070 : Int)-1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) < (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13965612252857472512017597749364797375744657833259052073005140470386900984698890931616139541889366609195038628044290713275475394659190542072311755941730627356532465496752127 rfl
  have hInt17 : (18656836513626291855420657856351335595994045262370843817301218096576771037423622473146370488208863775577371167006122049580460909515061347259592582129239939771750798743011303 : Int) * 1099511627776 ≤ (1139402875070 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4038036090571307773054945583186997961446873419977804269152962054141834895526819120241845965903106255134838134657289677275219516343179119720995145799837372643467534503247872 rfl
  have hBridge18 : (rup q11EdgeS004G036082E0AtanPositive.hi) = N3.frac (1139402875070) 1099511627776 := root129_rup_cert (1139402875070 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082E0AtanValue.lo = N3.frac (284850718767) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G036082E0AtanValue.hi = N3.frac (569701437535) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139402875068 : Int) * 274877906944 = (284850718767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082E0AtanPositive.lo) = q11EdgeS004G036082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1139402875070 : Int) * 549755813888 = (569701437535 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082E0AtanPositive.hi) = q11EdgeS004G036082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082E0 : EV := ⟨⟨((574159543155 : Rat) / 1099511627776), ((71769942895 : Rat) / 137438953472)⟩, ⟨((759421162327 : Rat) / 1099511627776), ((94927645291 : Rat) / 137438953472)⟩, ⟨((284850718767 : Rat) / 274877906944), ((569701437535 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G036082E0AtU_exact : edge q11EdgeS004G036082E0U q11EdgeS004G036082Y = q11EdgeS004G036082E0 := by
  refine q11Edge082_exact q11EdgeS004G036082E0U q11EdgeS004G036082Y q11EdgeS004G036082E0LogArgument q11EdgeS004G036082E0AtanArgument q11EdgeS004G036082E0LogValue q11EdgeS004G036082E0AtanValue q11EdgeS004G036082E0
    q11EdgeS004G036082E0LogArgument_exact q11EdgeS004G036082E0AtanArgument_exact q11EdgeS004G036082E0LogValue_exact q11EdgeS004G036082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082E0U = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt17 : 0 < (3264803286055625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264803286055624 rfl
  have hInt18 : (0 : Int) * 3264803286055625 ≤ (5605035939744992 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5605035939744992 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082E0LogValue.lo = N3.frac (759421162327) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082E0LogValue.hi = N3.frac (94927645291) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (759421162327 : Int) * (1099511627776 : Int) = (759421162327 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.lo) = N3.frac (759421162327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (94927645291 : Int) * (137438953472 : Int) = (94927645291 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.hi) = N3.frac (94927645291) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082E0AtanValue.lo = N3.frac (284850718767) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G036082E0AtanValue.hi = N3.frac (569701437535) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((759421162327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-340090465449 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.lo) - (1 : Rat)) = N3.frac (-340090465449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (112177786731857937694720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5605035939744992 : Int) * (-340090465449 : Int) * (112177786731857937694720000 : Int) = (-59569352550195232738961919 : Int) * 3264803286055625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.lo) - (1 : Rat))) = N3.frac (-59569352550195232738961919) (112177786731857937694720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (284850718767 : Int) * (89742229385486350155776 : Int) = (94518431120506618828125 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.lo) = N3.frac (94518431120506618828125) (89742229385486350155776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (112177786731857937694720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (112177786731857937694720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-59569352550195232738961919 : Int) * 89742229385486350155776 + (94518431120506618828125 : Int) * 112177786731857937694720000) * (112177786731857937694720000 : Int) = (58578686350438040796194331 : Int) * 112177786731857937694720000 * 89742229385486350155776 := rfl
  have hBridge57 : ((q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.lo)) = N3.frac (58578686350438040796194331) (112177786731857937694720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((94927645291 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-42511308181 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.hi) - (1 : Rat)) = N3.frac (-42511308181) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14022223341482242211840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5605035939744992 : Int) * (-42511308181 : Int) * (14022223341482242211840000 : Int) = (-7446169068752509420730611 : Int) * 3264803286055625 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.hi) - (1 : Rat))) = N3.frac (-7446169068752509420730611) (14022223341482242211840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (569701437535 : Int) * (179484458770972700311552 : Int) = (189036862241345055078125 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.hi) = N3.frac (189036862241345055078125) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14022223341482242211840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (112177786731857937694720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7446169068752509420730611 : Int) * 179484458770972700311552 + (189036862241345055078125 : Int) * 14022223341482242211840000) * (112177786731857937694720000 : Int) = (58578686350820584057983237 : Int) * 14022223341482242211840000 * 179484458770972700311552 := rfl
  have hBridge77 : ((q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.hi)) = N3.frac (58578686350820584057983237) (112177786731857937694720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (112177786731857937694720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (574159543155 : Int) * 112177786731857937694720000 ≤ (58578686350438040796194331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47309015295034888191737856 rfl
  have hInt80 : (58578686350438040796194331 : Int) * 1099511627776 < ((574159543155 : Int)+1) * 112177786731857937694720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64868771436823049502982143 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.lo))) = N3.frac (574159543155) 1099511627776 := root129_rdn_cert (574159543155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (112177786731857937694720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((574159543160 : Int)-1) * 112177786731857937694720000 < (58578686350820584057983237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19208632831863675171110911 rfl
  have hInt84 : (58578686350820584057983237 : Int) * 1099511627776 ≤ (574159543160 : Int) * 112177786731857937694720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92969153899994262523609088 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.hi))) = N3.frac (574159543160) 1099511627776 := root129_rup_cert (574159543160 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082E0.g.lo = N3.frac (574159543155) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (574159543155 : Int) * 1099511627776 = (574159543155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.lo))) = q11EdgeS004G036082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082E0.g.hi = N3.frac (71769942895) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (574159543160 : Int) * 137438953472 = (71769942895 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082E0AtanValue.hi))) = q11EdgeS004G036082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082E0.l.lo = N3.frac (759421162327) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (759421162327 : Int) * 1099511627776 = (759421162327 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.lo) = q11EdgeS004G036082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082E0.l.hi = N3.frac (94927645291) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (94927645291 : Int) * 137438953472 = (94927645291 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082E0LogValue.hi) = q11EdgeS004G036082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082E0.a.lo = N3.frac (284850718767) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (284850718767 : Int) * 274877906944 = (284850718767 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G036082E0AtanValue.lo = q11EdgeS004G036082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082E0.a.hi = N3.frac (569701437535) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (569701437535 : Int) * 549755813888 = (569701437535 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G036082E0AtanValue.hi = q11EdgeS004G036082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082E0_exact : edge (q11EdgeS004G036082X) q11EdgeS004G036082Y = q11EdgeS004G036082E0 := by
  rw [q11EdgeS004G036082E0U_exact]
  exact q11EdgeS004G036082E0AtU_exact

end Li2Lean.P0.Q11Data
end
