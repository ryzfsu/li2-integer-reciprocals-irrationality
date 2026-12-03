/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G016.Coordinates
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
def q11EdgeS002G016082E2U : Rat := ((30826383931836478241 : Rat) / 78554548910875045000)
def q11EdgeS002G016082E2LogArgument : Rat := ((1126250121587972421302249286589666454081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082E2AtanArgument : Rat := ((30826383931836478241 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082E2U_exact : q11EdgeS002G016082X - 2 = q11EdgeS002G016082E2U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 1 - (2 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (30826383931836478241 : Int) * 78554548910875045000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082X - (2 : Rat)) = N3.frac (30826383931836478241) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082E2U = N3.frac (30826383931836478241) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30826383931836478241 : Int) * 78554548910875045000 = (30826383931836478241 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X - (2 : Rat)) = q11EdgeS002G016082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082E2LogArgument_exact : q11EdgeS002G016082E2U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082E2LogArgument := by
  have hBridge1 : q11EdgeS002G016082E2U = N3.frac (30826383931836478241) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30826383931836478241 : Int) * (30826383931836478241 : Int) * (6170817154591059718602667603752025000000 : Int) = (950265946312986211575686786589666454081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082E2U * q11EdgeS002G016082E2U) = N3.frac (950265946312986211575686786589666454081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2U ^ 2) = (q11EdgeS002G016082E2U * q11EdgeS002G016082E2U) := pow_two q11EdgeS002G016082E2U
  have hBridge8 : (q11EdgeS002G016082E2U ^ 2) = N3.frac (950265946312986211575686786589666454081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((950265946312986211575686786589666454081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (1126250121587972421302249286589666454081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082E2U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (1126250121587972421302249286589666454081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082E2LogArgument = N3.frac (1126250121587972421302249286589666454081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1126250121587972421302249286589666454081 : Int) * 6170817154591059718602667603752025000000 = (1126250121587972421302249286589666454081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082E2U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082E2AtanArgument_exact : q11EdgeS002G016082E2U / q11EdgeS002G016082Y = q11EdgeS002G016082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G016082E2U = N3.frac (30826383931836478241) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30826383931836478241 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (30826383931836478241 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082E2U / q11EdgeS002G016082Y) = N3.frac (30826383931836478241) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082E2AtanArgument = N3.frac (30826383931836478241) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30826383931836478241 : Int) * 13265902731250000000 = (30826383931836478241 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082E2U / q11EdgeS002G016082Y) = q11EdgeS002G016082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082E2LogK : Int := -2
def q11EdgeS002G016082E2LogDown : Rat := ((802697648267 : Rat) / 1099511627776)
def q11EdgeS002G016082E2LogUp : Rat := ((200674412067 : Rat) / 274877906944)
def q11EdgeS002G016082E2LogY : Rat := ((-296813979509 : Rat) / 1902209276043)
theorem q11EdgeS002G016082E2LogK_exact : logRed q11EdgeS002G016082E2LogArgument = q11EdgeS002G016082E2LogK := by
  have hBridge1 : q11EdgeS002G016082E2LogArgument = N3.frac (1126250121587972421302249286589666454081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2580282657867438175508219618298694959679 : Int) * 1126250121587972421302249286589666454081 + (470933360096799450528209489656320048288 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082E2LogArgument.num = (1126250121587972421302249286589666454081 : Int) ∧ q11EdgeS002G016082E2LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (-2580282657867438175508219618298694959679) (470933360096799450528209489656320048288) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1126250121587972421302249286589666454081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1126250121587972421302249286589666454081 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1126250121587972421302249286589666454081 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (771352144323882464825333450469003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126250121587972421302249286589666454081 : Int) * 8 * (771352144323882464825333450469003125000 : Int) = (1126250121587972421302249286589666454081 : Int) * 6170817154591059718602667603752025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G016082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1126250121587972421302249286589666454081) (771352144323882464825333450469003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (771352144323882464825333450469003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771352144323882464825333450469003124999 rfl
  have hInt42 : (4 : Int) * 771352144323882464825333450469003125000 < (1126250121587972421302249286589666454081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293341787468387404605414057892986862242 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G016082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1126250121587972421302249286589666454081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G016082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G016082E2LogDown_exact : rdn (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK) = q11EdgeS002G016082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G016082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G016082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G016082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G016082E2LogArgument = N3.frac (1126250121587972421302249286589666454081) (6170817154591059718602667603752025000000) := rfl
  have hInt11 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1126250121587972421302249286589666454081 : Int) * 4 * (1542704288647764929650666900938006250000 : Int) = (1126250121587972421302249286589666454081 : Int) * 6170817154591059718602667603752025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK) = N3.frac (1126250121587972421302249286589666454081) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1542704288647764929650666900938006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (802697648267 : Int) * 1542704288647764929650666900938006250000 ≤ (1126250121587972421302249286589666454081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1133420373003151557224217472754599403856 rfl
  have hInt19 : (1126250121587972421302249286589666454081 : Int) * 1099511627776 < ((802697648267 : Int)+1) * 1542704288647764929650666900938006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409283915644613372426449428183406846143 rfl
  have hBridge20 : (rdn (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK)) = N3.frac (802697648267) 1099511627776 := root129_rdn_cert (802697648267 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G016082E2LogDown = N3.frac (802697648267) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (802697648267 : Int) * 1099511627776 = (802697648267 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK)) = q11EdgeS002G016082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G016082E2LogUp_exact : rup (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK) = q11EdgeS002G016082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G016082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G016082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G016082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G016082E2LogArgument = N3.frac (1126250121587972421302249286589666454081) (6170817154591059718602667603752025000000) := rfl
  have hInt18 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126250121587972421302249286589666454081 : Int) * 4 * (1542704288647764929650666900938006250000 : Int) = (1126250121587972421302249286589666454081 : Int) * 6170817154591059718602667603752025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK) = N3.frac (1126250121587972421302249286589666454081) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1542704288647764929650666900938006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((802697648268 : Int)-1) * 1542704288647764929650666900938006250000 < (1126250121587972421302249286589666454081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133420373003151557224217472754599403855 rfl
  have hInt26 : (1126250121587972421302249286589666454081 : Int) * 1099511627776 ≤ (802697648268 : Int) * 1542704288647764929650666900938006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 409283915644613372426449428183406846144 rfl
  have hBridge27 : (rup (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK)) = N3.frac (802697648268) 1099511627776 := root129_rup_cert (802697648268 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G016082E2LogUp = N3.frac (200674412067) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (802697648268 : Int) * 274877906944 = (200674412067 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G016082E2LogArgument / pow2z q11EdgeS002G016082E2LogK)) = q11EdgeS002G016082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G016082E2LogY_exact : logCoordinate q11EdgeS002G016082E2LogDown = q11EdgeS002G016082E2LogY := by
  have hBridge1 : q11EdgeS002G016082E2LogDown = N3.frac (802697648267) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((802697648267 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-296813979509 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082E2LogDown - (1 : Rat)) = N3.frac (-296813979509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((802697648267 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1902209276043 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082E2LogDown + (1 : Rat)) = N3.frac (1902209276043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-296813979509 : Int) * 1099511627776 * (1902209276043 : Int) = (-296813979509 : Int) * 1099511627776 * (1902209276043 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082E2LogDown - (1 : Rat)) / (q11EdgeS002G016082E2LogDown + (1 : Rat))) = N3.frac (-296813979509) (1902209276043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082E2LogDown = ((q11EdgeS002G016082E2LogDown - (1 : Rat)) / (q11EdgeS002G016082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082E2LogDown = N3.frac (-296813979509) (1902209276043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt23 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-296813979509 : Int) * 1902209276043 = (-296813979509 : Int) * 1902209276043 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082E2LogDown = q11EdgeS002G016082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082E2LogH0 : Rat := ((240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388 : Rat) / 238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865)
def q11EdgeS002G016082E2LogH1 : Rat := ((22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883 : Rat) / 65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385)
def q11EdgeS002G016082E2LogH2 : Rat := ((3712545096441851984888250923446293066863224313258245626439257930318556689248 : Rat) / 18239398014669714108575182374365648054306297820029752809552372728829013853865)
def q11EdgeS002G016082E2LogH3 : Rat := ((146802647714399405263325500920693165285618961001095 : Rat) / 1008147101484604571734354689113295486154057486303677)
def q11EdgeS002G016082E2LogH4 : Rat := ((4510587586043566395338452 : Rat) / 39802401428504375911116339)
def q11EdgeS002G016082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082E2LogP1 : Rat := ((88098538431969071881081 : Rat) / 3618400129864034173737849)
def q11EdgeS002G016082E2LogP2 : Rat := ((7761352473849131574477570980958523867805728561 : Rat) / 13092819499800059373173437520951889430572175146801)
def q11EdgeS002G016082E2LogP3 : Rat := ((683763809201455948951653476608982135145274916430228360943475957254441 : Rat) / 47375059778362893788506967206144540400795578753324033271564604490464971049)
def q11EdgeS002G016082E2LogP4 : Rat := ((60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721 : Rat) / 171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601)
def q11EdgeS002G016082E2LogP5 : Rat := ((5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401 : Rat) / 620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249)
def q11EdgeS002G016082E2LogP6 : Rat := ((467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481 : Rat) / 2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401)
theorem q11EdgeS002G016082E2LogH6_exact : hsum (q11EdgeS002G016082E2LogY ^ 2) 6 0 = q11EdgeS002G016082E2LogH6 := by
  have hBridge1 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt2 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge6 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge8 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082E2LogH5_exact : hsum (q11EdgeS002G016082E2LogY ^ 2) 5 1 = q11EdgeS002G016082E2LogH5 := by
  have hBridge1 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt2 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge6 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge8 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88098538431969071881081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3618400129864034173737849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH6)) = q11EdgeS002G016082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 5 0 q11EdgeS002G016082E2LogH6 q11EdgeS002G016082E2LogH5 q11EdgeS002G016082E2LogH6_exact hBridge32
theorem q11EdgeS002G016082E2LogH4_exact : hsum (q11EdgeS002G016082E2LogY ^ 2) 4 2 = q11EdgeS002G016082E2LogH4 := by
  have hBridge1 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt2 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge6 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge8 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E2LogH4 = N3.frac (4510587586043566395338452) (39802401428504375911116339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39802401428504375911116339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88098538431969071881081 : Int) * (1 : Int) * (39802401428504375911116339 : Int) = (88098538431969071881081 : Int) * 3618400129864034173737849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH5) = N3.frac (88098538431969071881081) (39802401428504375911116339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39802401428504375911116339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39802401428504375911116339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39802401428504375911116339 + (88098538431969071881081 : Int) * 9) * (39802401428504375911116339 : Int) = (4510587586043566395338452 : Int) * 9 * 39802401428504375911116339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH5)) = N3.frac (4510587586043566395338452) (39802401428504375911116339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39802401428504375911116339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39802401428504375911116339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4510587586043566395338452 : Int) * 39802401428504375911116339 = (4510587586043566395338452 : Int) * 39802401428504375911116339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH5)) = q11EdgeS002G016082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 4 1 q11EdgeS002G016082E2LogH5 q11EdgeS002G016082E2LogH4 q11EdgeS002G016082E2LogH5_exact hBridge32
theorem q11EdgeS002G016082E2LogH3_exact : hsum (q11EdgeS002G016082E2LogY ^ 2) 3 3 = q11EdgeS002G016082E2LogH3 := by
  have hBridge1 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt2 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge6 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge8 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E2LogH3 = N3.frac (146802647714399405263325500920693165285618961001095) (1008147101484604571734354689113295486154057486303677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E2LogH4 = N3.frac (4510587586043566395338452) (39802401428504375911116339) := rfl
  have hInt19 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39802401428504375911116339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144021014497800653104907812730470783736293926614811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88098538431969071881081 : Int) * (4510587586043566395338452 : Int) * (144021014497800653104907812730470783736293926614811 : Int) = (397376173799821736916812598603197364189290626612 : Int) * 3618400129864034173737849 * 39802401428504375911116339 := rfl
  have hBridge23 : ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH4) = N3.frac (397376173799821736916812598603197364189290626612) (144021014497800653104907812730470783736293926614811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144021014497800653104907812730470783736293926614811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1008147101484604571734354689113295486154057486303677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144021014497800653104907812730470783736293926614811 + (397376173799821736916812598603197364189290626612 : Int) * 7) * (1008147101484604571734354689113295486154057486303677 : Int) = (146802647714399405263325500920693165285618961001095 : Int) * 7 * 144021014497800653104907812730470783736293926614811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH4)) = N3.frac (146802647714399405263325500920693165285618961001095) (1008147101484604571734354689113295486154057486303677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1008147101484604571734354689113295486154057486303677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1008147101484604571734354689113295486154057486303677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146802647714399405263325500920693165285618961001095 : Int) * 1008147101484604571734354689113295486154057486303677 = (146802647714399405263325500920693165285618961001095 : Int) * 1008147101484604571734354689113295486154057486303677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH4)) = q11EdgeS002G016082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 3 2 q11EdgeS002G016082E2LogH4 q11EdgeS002G016082E2LogH3 q11EdgeS002G016082E2LogH4_exact hBridge32
theorem q11EdgeS002G016082E2LogH2_exact : hsum (q11EdgeS002G016082E2LogY ^ 2) 2 4 = q11EdgeS002G016082E2LogH2 := by
  have hBridge1 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt2 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge6 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge8 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E2LogH2 = N3.frac (3712545096441851984888250923446293066863224313258245626439257930318556689248) (18239398014669714108575182374365648054306297820029752809552372728829013853865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E2LogH3 = N3.frac (146802647714399405263325500920693165285618961001095) (1008147101484604571734354689113295486154057486303677) := rfl
  have hInt19 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1008147101484604571734354689113295486154057486303677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3647879602933942821715036474873129610861259564005950561910474545765802770773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88098538431969071881081 : Int) * (146802647714399405263325500920693165285618961001095 : Int) * (3647879602933942821715036474873129610861259564005950561910474545765802770773 : Int) = (12933098701581832634642889714632691200392949850459012905756676910550783695 : Int) * 3618400129864034173737849 * 1008147101484604571734354689113295486154057486303677 := rfl
  have hBridge23 : ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH3) = N3.frac (12933098701581832634642889714632691200392949850459012905756676910550783695) (3647879602933942821715036474873129610861259564005950561910474545765802770773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3647879602933942821715036474873129610861259564005950561910474545765802770773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18239398014669714108575182374365648054306297820029752809552372728829013853865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3647879602933942821715036474873129610861259564005950561910474545765802770773 + (12933098701581832634642889714632691200392949850459012905756676910550783695 : Int) * 5) * (18239398014669714108575182374365648054306297820029752809552372728829013853865 : Int) = (3712545096441851984888250923446293066863224313258245626439257930318556689248 : Int) * 5 * 3647879602933942821715036474873129610861259564005950561910474545765802770773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH3)) = N3.frac (3712545096441851984888250923446293066863224313258245626439257930318556689248) (18239398014669714108575182374365648054306297820029752809552372728829013853865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18239398014669714108575182374365648054306297820029752809552372728829013853865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18239398014669714108575182374365648054306297820029752809552372728829013853865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3712545096441851984888250923446293066863224313258245626439257930318556689248 : Int) * 18239398014669714108575182374365648054306297820029752809552372728829013853865 = (3712545096441851984888250923446293066863224313258245626439257930318556689248 : Int) * 18239398014669714108575182374365648054306297820029752809552372728829013853865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH3)) = q11EdgeS002G016082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 2 3 q11EdgeS002G016082E2LogH3 q11EdgeS002G016082E2LogH2 q11EdgeS002G016082E2LogH3_exact hBridge32
theorem q11EdgeS002G016082E2LogH1_exact : hsum (q11EdgeS002G016082E2LogY ^ 2) 1 5 = q11EdgeS002G016082E2LogH1 := by
  have hBridge1 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt2 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge6 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge8 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E2LogH1 = N3.frac (22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883) (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E2LogH2 = N3.frac (3712545096441851984888250923446293066863224313258245626439257930318556689248) (18239398014669714108575182374365648054306297820029752809552372728829013853865) := rfl
  have hInt19 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18239398014669714108575182374365648054306297820029752809552372728829013853865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88098538431969071881081 : Int) * (3712545096441851984888250923446293066863224313258245626439257930318556689248 : Int) * (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) = (327069796859300821507698153282535519623498654331736688441886656958638319470686603042298494927317088 : Int) * 3618400129864034173737849 * 18239398014669714108575182374365648054306297820029752809552372728829013853865 := rfl
  have hBridge23 : ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH2) = N3.frac (327069796859300821507698153282535519623498654331736688441886656958638319470686603042298494927317088) (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 + (327069796859300821507698153282535519623498654331736688441886656958638319470686603042298494927317088 : Int) * 3) * (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) = (22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883 : Int) * 3 * 65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH2)) = N3.frac (22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883) (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883 : Int) * 65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 = (22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883 : Int) * 65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH2)) = q11EdgeS002G016082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 1 4 q11EdgeS002G016082E2LogH2 q11EdgeS002G016082E2LogH1 q11EdgeS002G016082E2LogH2_exact hBridge32
theorem q11EdgeS002G016082E2LogH0_exact : hsum (q11EdgeS002G016082E2LogY ^ 2) 0 6 = q11EdgeS002G016082E2LogH0 := by
  have hBridge1 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt2 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge6 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge8 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E2LogH0 = N3.frac (240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388) (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E2LogH1 = N3.frac (22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883) (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385) := rfl
  have hInt19 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88098538431969071881081 : Int) * (22326216511833534360155188084375339189399430618819402197363678576511348219298967288978480885495795883 : Int) * (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) = (1966907043408229101735235038014106326057973093074697940297339549923135509822739198188102050960701347478044293058656025389523 : Int) * 3618400129864034173737849 * 65997440144922700615942469793278411009327795893462996526765375758658129699484842057808547171705436385 := rfl
  have hBridge23 : ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH1) = N3.frac (1966907043408229101735235038014106326057973093074697940297339549923135509822739198188102050960701347478044293058656025389523) (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 + (1966907043408229101735235038014106326057973093074697940297339549923135509822739198188102050960701347478044293058656025389523 : Int) * 1) * (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) = (240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388 : Int) * 1 * 238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH1)) = N3.frac (240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388) (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388 : Int) * 238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 = (240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388 : Int) * 238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082E2LogY ^ 2) * q11EdgeS002G016082E2LogH1)) = q11EdgeS002G016082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 0 5 q11EdgeS002G016082E2LogH1 q11EdgeS002G016082E2LogH0 q11EdgeS002G016082E2LogH1_exact hBridge32
theorem q11EdgeS002G016082E2LogP0_exact : (q11EdgeS002G016082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082E2LogP0 := by
  have hBridge1 : q11EdgeS002G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082E2LogP1_exact : (q11EdgeS002G016082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082E2LogP1 := by
  have hBridge1 : q11EdgeS002G016082E2LogP1 = N3.frac (88098538431969071881081) (3618400129864034173737849) := rfl
  have hBridge2 : q11EdgeS002G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt4 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge8 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge10 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (88098538431969071881081 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1 * 3618400129864034173737849 := rfl
  have hBridge15 : (q11EdgeS002G016082E2LogP0 * (q11EdgeS002G016082E2LogY ^ 2)) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88098538431969071881081 : Int) * 3618400129864034173737849 = (88098538431969071881081 : Int) * 3618400129864034173737849 := rfl
  have hBridge19 : (q11EdgeS002G016082E2LogP0 * (q11EdgeS002G016082E2LogY ^ 2)) = q11EdgeS002G016082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 0 q11EdgeS002G016082E2LogP0 q11EdgeS002G016082E2LogP1 q11EdgeS002G016082E2LogP0_exact hBridge19
theorem q11EdgeS002G016082E2LogP2_exact : (q11EdgeS002G016082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082E2LogP2 := by
  have hBridge1 : q11EdgeS002G016082E2LogP2 = N3.frac (7761352473849131574477570980958523867805728561) (13092819499800059373173437520951889430572175146801) := rfl
  have hBridge2 : q11EdgeS002G016082E2LogP1 = N3.frac (88098538431969071881081) (3618400129864034173737849) := rfl
  have hBridge3 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt4 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge8 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge10 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge9.trans hBridge8
  have hInt11 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13092819499800059373173437520951889430572175146801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88098538431969071881081 : Int) * (88098538431969071881081 : Int) * (13092819499800059373173437520951889430572175146801 : Int) = (7761352473849131574477570980958523867805728561 : Int) * 3618400129864034173737849 * 3618400129864034173737849 := rfl
  have hBridge15 : (q11EdgeS002G016082E2LogP1 * (q11EdgeS002G016082E2LogY ^ 2)) = N3.frac (7761352473849131574477570980958523867805728561) (13092819499800059373173437520951889430572175146801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13092819499800059373173437520951889430572175146801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13092819499800059373173437520951889430572175146801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7761352473849131574477570980958523867805728561 : Int) * 13092819499800059373173437520951889430572175146801 = (7761352473849131574477570980958523867805728561 : Int) * 13092819499800059373173437520951889430572175146801 := rfl
  have hBridge19 : (q11EdgeS002G016082E2LogP1 * (q11EdgeS002G016082E2LogY ^ 2)) = q11EdgeS002G016082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 1 q11EdgeS002G016082E2LogP1 q11EdgeS002G016082E2LogP2 q11EdgeS002G016082E2LogP1_exact hBridge19
theorem q11EdgeS002G016082E2LogP3_exact : (q11EdgeS002G016082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082E2LogP3 := by
  have hBridge1 : q11EdgeS002G016082E2LogP3 = N3.frac (683763809201455948951653476608982135145274916430228360943475957254441) (47375059778362893788506967206144540400795578753324033271564604490464971049) := rfl
  have hBridge2 : q11EdgeS002G016082E2LogP2 = N3.frac (7761352473849131574477570980958523867805728561) (13092819499800059373173437520951889430572175146801) := rfl
  have hBridge3 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt4 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge8 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge10 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge9.trans hBridge8
  have hInt11 : (13092819499800059373173437520951889430572175146801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47375059778362893788506967206144540400795578753324033271564604490464971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7761352473849131574477570980958523867805728561 : Int) * (88098538431969071881081 : Int) * (47375059778362893788506967206144540400795578753324033271564604490464971049 : Int) = (683763809201455948951653476608982135145274916430228360943475957254441 : Int) * 13092819499800059373173437520951889430572175146801 * 3618400129864034173737849 := rfl
  have hBridge15 : (q11EdgeS002G016082E2LogP2 * (q11EdgeS002G016082E2LogY ^ 2)) = N3.frac (683763809201455948951653476608982135145274916430228360943475957254441) (47375059778362893788506967206144540400795578753324033271564604490464971049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47375059778362893788506967206144540400795578753324033271564604490464971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47375059778362893788506967206144540400795578753324033271564604490464971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (683763809201455948951653476608982135145274916430228360943475957254441 : Int) * 47375059778362893788506967206144540400795578753324033271564604490464971049 = (683763809201455948951653476608982135145274916430228360943475957254441 : Int) * 47375059778362893788506967206144540400795578753324033271564604490464971049 := rfl
  have hBridge19 : (q11EdgeS002G016082E2LogP2 * (q11EdgeS002G016082E2LogY ^ 2)) = q11EdgeS002G016082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 2 q11EdgeS002G016082E2LogP2 q11EdgeS002G016082E2LogP3 q11EdgeS002G016082E2LogP2_exact hBridge19
theorem q11EdgeS002G016082E2LogP4_exact : (q11EdgeS002G016082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082E2LogP4 := by
  have hBridge1 : q11EdgeS002G016082E2LogP4 = N3.frac (60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721) (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601) := rfl
  have hBridge2 : q11EdgeS002G016082E2LogP3 = N3.frac (683763809201455948951653476608982135145274916430228360943475957254441) (47375059778362893788506967206144540400795578753324033271564604490464971049) := rfl
  have hBridge3 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt4 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge8 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge10 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge9.trans hBridge8
  have hInt11 : (47375059778362893788506967206144540400795578753324033271564604490464971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (683763809201455948951653476608982135145274916430228360943475957254441 : Int) * (88098538431969071881081 : Int) * (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 : Int) = (60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721 : Int) * 47375059778362893788506967206144540400795578753324033271564604490464971049 * 3618400129864034173737849 := rfl
  have hBridge15 : (q11EdgeS002G016082E2LogP3 * (q11EdgeS002G016082E2LogY ^ 2)) = N3.frac (60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721) (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721 : Int) * 171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 = (60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721 : Int) * 171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 := rfl
  have hBridge19 : (q11EdgeS002G016082E2LogP3 * (q11EdgeS002G016082E2LogY ^ 2)) = q11EdgeS002G016082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 3 q11EdgeS002G016082E2LogP3 q11EdgeS002G016082E2LogP4 q11EdgeS002G016082E2LogP3_exact hBridge19
theorem q11EdgeS002G016082E2LogP5_exact : (q11EdgeS002G016082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082E2LogP5 := by
  have hBridge1 : q11EdgeS002G016082E2LogP5 = N3.frac (5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401) (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249) := rfl
  have hBridge2 : q11EdgeS002G016082E2LogP4 = N3.frac (60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721) (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601) := rfl
  have hBridge3 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt4 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge8 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge10 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge9.trans hBridge8
  have hInt11 : (171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60238592223324034620668782862965708937391177743994741911158882510134773361733329288011130721 : Int) * (88098538431969071881081 : Int) * (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 : Int) = (5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401 : Int) * 171421922454344676924525895566956911712539729593410380589000975996514622596064524825476745900533601 * 3618400129864034173737849 := rfl
  have hBridge15 : (q11EdgeS002G016082E2LogP4 * (q11EdgeS002G016082E2LogY ^ 2)) = N3.frac (5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401) (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401 : Int) * 620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 = (5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401 : Int) * 620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 := rfl
  have hBridge19 : (q11EdgeS002G016082E2LogP4 * (q11EdgeS002G016082E2LogY ^ 2)) = q11EdgeS002G016082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 4 q11EdgeS002G016082E2LogP4 q11EdgeS002G016082E2LogP5 q11EdgeS002G016082E2LogP4_exact hBridge19
theorem q11EdgeS002G016082E2LogP6_exact : (q11EdgeS002G016082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082E2LogP6 := by
  have hBridge1 : q11EdgeS002G016082E2LogP6 = N3.frac (467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481) (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401) := rfl
  have hBridge2 : q11EdgeS002G016082E2LogP5 = N3.frac (5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401) (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249) := rfl
  have hBridge3 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hInt4 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge8 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge10 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge9.trans hBridge8
  have hInt11 : (620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5306931932074225724474491194247428581147185761570029051995264204961341925256896950921910994855608975620065257789401 : Int) * (88098538431969071881081 : Int) * (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 : Int) = (467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481 : Int) * 620273106470343174722561151027768098595459857334783108012251918909515381050541335476078802383093386080086410684709789964249 * 3618400129864034173737849 := rfl
  have hBridge15 : (q11EdgeS002G016082E2LogP5 * (q11EdgeS002G016082E2LogY ^ 2)) = N3.frac (467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481) (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481 : Int) * 2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 = (467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481 : Int) * 2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 := rfl
  have hBridge19 : (q11EdgeS002G016082E2LogP5 * (q11EdgeS002G016082E2LogY ^ 2)) = q11EdgeS002G016082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2LogY ^ 2) 5 q11EdgeS002G016082E2LogP5 q11EdgeS002G016082E2LogP6 q11EdgeS002G016082E2LogP5_exact hBridge19
def q11EdgeS002G016082E2LogPositive : QI := ⟨((-58443771991 : Rat) / 34359738368), ((-1870200703563 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G016082E2LogPositive_exact : logPos q11EdgeS002G016082E2LogArgument q11EdgeS002G016082E2LogK = q11EdgeS002G016082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082E2LogArgument q11EdgeS002G016082E2LogK q11EdgeS002G016082E2LogDown q11EdgeS002G016082E2LogUp q11EdgeS002G016082E2LogY q11EdgeS002G016082E2LogH0 q11EdgeS002G016082E2LogP6 q11EdgeS002G016082E2LogPositive
    q11EdgeS002G016082E2LogDown_exact q11EdgeS002G016082E2LogUp_exact q11EdgeS002G016082E2LogY_exact q11EdgeS002G016082E2LogH0_exact q11EdgeS002G016082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E2LogDown = N3.frac (802697648267) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082E2LogUp = N3.frac (200674412067) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G016082E2LogY = N3.frac (-296813979509) (1902209276043) := rfl
  have hBridge7 : q11EdgeS002G016082E2LogH0 = N3.frac (240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388) (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865) := rfl
  have hBridge8 : q11EdgeS002G016082E2LogP6 = N3.frac (467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481) (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (802697648267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802697648266 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1902209276043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1902209276042 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-296813979509 : Int) * 1 < (0 : Int) * 1902209276043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296813979508 rfl
  have hBridge16 : q11EdgeS002G016082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082E2LogY) = N3.frac (296813979509) (1902209276043) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-296813979509) (1902209276043))
  have hInt18 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-296813979509 : Int) * (240772053034490351369921278183704824285310018166966194525014328330086557214281153356478440968451654988311312406671925161625388 : Int) * (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 : Int) = (-71464511215719080421770024341761252453124453301922321802443310836897709581196002374514678550010275639157771515186818269808259426966174492 : Int) * 1902209276043 * 238805145991082122268186043145690717959252045073891496584716988780163421704458414158290338917490953640833268113613269136235865 := rfl
  have hBridge22 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0) = N3.frac (-71464511215719080421770024341761252453124453301922321802443310836897709581196002374514678550010275639157771515186818269808259426966174492) (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-71464511215719080421770024341761252453124453301922321802443310836897709581196002374514678550010275639157771515186818269808259426966174492 : Int) * (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 : Int) = (-142929022431438160843540048683522504906248906603844643604886621673795419162392004749029357100020551278315543030373636539616518853932348984 : Int) * 1 * 454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) = N3.frac (-142929022431438160843540048683522504906248906603844643604886621673795419162392004749029357100020551278315543030373636539616518853932348984) (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4269311440058862957655761678443078789246357466466129498499898735824677535952853952516860116365100205658095768668773541159930745922786893091881506775023630573243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296813979509 : Int) * (467532946773685055042368775396511268180932872664452713493885288404114312310981739130995427892647180259496842272075390210703781014814222481 : Int) * (4269311440058862957655761678443078789246357466466129498499898735824677535952853952516860116365100205658095768668773541159930745922786893091881506775023630573243 : Int) = (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829 : Int) * 1902209276043 * 2244396289003457639131296613422903440235969398424899077386072044103036136207141174018727183350300798750827264035741127784508752142187018096408160401 := rfl
  have hBridge32 : ((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) = N3.frac (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829) (4269311440058862957655761678443078789246357466466129498499898735824677535952853952516860116365100205658095768668773541159930745922786893091881506775023630573243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1902209276043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-296813979509 : Int) * (-296813979509 : Int) * (3618400129864034173737849 : Int) = (88098538431969071881081 : Int) * 1902209276043 * 1902209276043 := rfl
  have hBridge37 : (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) = N3.frac (88098538431969071881081) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082E2LogY ^ 2) = (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogY) := pow_two q11EdgeS002G016082E2LogY
  have hBridge39 : (q11EdgeS002G016082E2LogY ^ 2) = N3.frac (88098538431969071881081) (3618400129864034173737849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3618400129864034173737849 - (88098538431969071881081 : Int) * 1) * (3618400129864034173737849 : Int) = (3530301591432065101856768 : Int) * 1 * 3618400129864034173737849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2)) = N3.frac (3530301591432065101856768) (3618400129864034173737849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4269311440058862957655761678443078789246357466466129498499898735824677535952853952516860116365100205658095768668773541159930745922786893091881506775023630573243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3618400129864034173737849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4165364921022505269045688114722569042962711943660637059147917411022831200498859509429459723069202779880677370681695817656068229593271150220256236138569427582976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3530301591432065101856768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829 : Int) * 3618400129864034173737849 * (4165364921022505269045688114722569042962711943660637059147917411022831200498859509429459723069202779880677370681695817656068229593271150220256236138569427582976 : Int) = (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829 : Int) * 4269311440058862957655761678443078789246357466466129498499898735824677535952853952516860116365100205658095768668773541159930745922786893091881506775023630573243 * (3530301591432065101856768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))) = N3.frac (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829) (4165364921022505269045688114722569042962711943660637059147917411022831200498859509429459723069202779880677370681695817656068229593271150220256236138569427582976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4165364921022505269045688114722569042962711943660637059147917411022831200498859509429459723069202779880677370681695817656068229593271150220256236138569427582976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829 : Int) * (2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 : Int) = (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829 : Int) * 1 * 4165364921022505269045688114722569042962711943660637059147917411022831200498859509429459723069202779880677370681695817656068229593271150220256236138569427582976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2)))) = N3.frac (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829) (2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G016082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G016082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G016082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G016082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((200674412067 : Int) * 1099511627776 - (802697648267 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G016082E2LogUp - q11EdgeS002G016082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (802697648267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (802697648267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (802697648267 : Int) = (1 : Int) * 1099511627776 * (802697648267 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082E2LogUp - q11EdgeS002G016082E2LogDown) / q11EdgeS002G016082E2LogDown) = N3.frac (1) (802697648267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (801832747296832264291294962084094540770322049154672633885974101621895006096030455565170996690821535127030393856226444898793134196704696417399325456674614809722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-142929022431438160843540048683522504906248906603844643604886621673795419162392004749029357100020551278315543030373636539616518853932348984 : Int) * 2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 - (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829 : Int) * 454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195) * (801832747296832264291294962084094540770322049154672633885974101621895006096030455565170996690821535127030393856226444898793134196704696417399325456674614809722880 : Int) = (-252291277729194306215730244866446465926746689465087455588842569970350384167139051031706906583486587385868971964208187285831692876164024219105600255105720018766021 : Int) * 454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 * 2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) = N3.frac (-252291277729194306215730244866446465926746689465087455588842569970350384167139051031706906583486587385868971964208187285831692876164024219105600255105720018766021) (801832747296832264291294962084094540770322049154672633885974101621895006096030455565170996690821535127030393856226444898793134196704696417399325456674614809722880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (801832747296832264291294962084094540770322049154672633885974101621895006096030455565170996690821535127030393856226444898793134196704696417399325456674614809722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (76468729715045191220407005508813337399513440051524413479421053087415218934634252125279521626550820839598693261740345468406022472067327157726223512332402688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-252291277729194306215730244866446465926746689465087455588842569970350384167139051031706906583486587385868971964208187285831692876164024219105600255105720018766021 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 801832747296832264291294962084094540770322049154672633885974101621895006096030455565170996690821535127030393856226444898793134196704696417399325456674614809722880) * (76468729715045191220407005508813337399513440051524413479421053087415218934634252125279521626550820839598693261740345468406022472067327157726223512332402688000000000000000000000 : Int) = (-130068539988333043255043157438250541072807311356340225921836404495087421775459751094230233293298100749135601773292459333277667179988534344973955843575192034536516703883103034293 : Int) * 801832747296832264291294962084094540770322049154672633885974101621895006096030455565170996690821535127030393856226444898793134196704696417399325456674614809722880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) + ((q11EdgeS002G016082E2LogK : Rat) * L2.hi)) = N3.frac (-130068539988333043255043157438250541072807311356340225921836404495087421775459751094230233293298100749135601773292459333277667179988534344973955843575192034536516703883103034293) (76468729715045191220407005508813337399513440051524413479421053087415218934634252125279521626550820839598693261740345468406022472067327157726223512332402688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-142929022431438160843540048683522504906248906603844643604886621673795419162392004749029357100020551278315543030373636539616518853932348984 : Int) * 2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 + (138770314483466943587765182827361518903943013371531373935673515789175340805565360354100460401300867213308925044793989872903011250599891856917301141829 : Int) * 454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195) * (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 : Int) = (-84097092540780388021153566101289091716559439969683778430921137346627259003158012870473859703609744292289101403320105000446773558009568518714561175093132713185897 : Int) * 454257363871039247533926182223001102984453731033774348159148310245557616079667553101441326798841575235131125981666012956517740699741882195 * 2082682460511252634522844057361284521481355971830318529573958705511415600249429754714729861534601389940338685340847908828034114796635575110128118069284713791488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) = N3.frac (-84097092540780388021153566101289091716559439969683778430921137346627259003158012870473859703609744292289101403320105000446773558009568518714561175093132713185897) (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (802697648267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-84097092540780388021153566101289091716559439969683778430921137346627259003158012870473859703609744292289101403320105000446773558009568518714561175093132713185897 : Int) * 802697648267 + (1 : Int) * 267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960) * (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 : Int) = (-84097092540447413852100845370888552136292615211703591675300402866108899998022084261988160141604746511968867088854823004267503342117437367124297786989621725287017 : Int) * 267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 * 802697648267 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) + ((q11EdgeS002G016082E2LogUp - q11EdgeS002G016082E2LogDown) / q11EdgeS002G016082E2LogDown)) = N3.frac (-84097092540447413852100845370888552136292615211703591675300402866108899998022084261988160141604746511968867088854823004267503342117437367124297786989621725287017) (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25489576571681730406802335169604445799837813350508137826473684362471739644878084041759840542183606946532897753913448489468674157355775719242074504110800896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-84097092540447413852100845370888552136292615211703591675300402866108899998022084261988160141604746511968867088854823004267503342117437367124297786989621725287017 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960) * (25489576571681730406802335169604445799837813350508137826473684362471739644878084041759840542183606946532897753913448489468674157355775719242074504110800896000000000000000000000 : Int) = (-43356179992682489617060660180770095809718722005644264784421071730552509762935641390000959869596770100598761716184418266144637672796643857498925974012907072458962019030123940889 : Int) * 267277582432277421430431654028031513590107349718224211295324700540631668698676818521723665563607178375676797952075481632931044732234898805799775152224871603240960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) + ((q11EdgeS002G016082E2LogUp - q11EdgeS002G016082E2LogDown) / q11EdgeS002G016082E2LogDown)) + ((q11EdgeS002G016082E2LogK : Rat) * L2.lo)) = N3.frac (-43356179992682489617060660180770095809718722005644264784421071730552509762935641390000959869596770100598761716184418266144637672796643857498925974012907072458962019030123940889) (25489576571681730406802335169604445799837813350508137826473684362471739644878084041759840542183606946532897753913448489468674157355775719242074504110800896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (76468729715045191220407005508813337399513440051524413479421053087415218934634252125279521626550820839598693261740345468406022472067327157726223512332402688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1870200703712 : Int) * 76468729715045191220407005508813337399513440051524413479421053087415218934634252125279521626550820839598693261740345468406022472067327157726223512332402688000000000000000000000 ≤ (-130068539988333043255043157438250541072807311356340225921836404495087421775459751094230233293298100749135601773292459333277667179988534344973955843575192034536516703883103034293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20429416126466241575869601946211431359191446175376664863318190932706357647711960651644011257380283076322616396521963742036143163715916704953192212325687056475202742578820677632 rfl
  have hInt115 : (-130068539988333043255043157438250541072807311356340225921836404495087421775459751094230233293298100749135601773292459333277667179988534344973955843575192034536516703883103034293 : Int) * 1099511627776 < ((-1870200703712 : Int)+1) * 76468729715045191220407005508813337399513440051524413479421053087415218934634252125279521626550820839598693261740345468406022472067327157726223512332402688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56039313588578949644537403562601906040321993876147748616102862154708861286922291473635510369170537763276076865218381726369879308351410452773031300006715631524797257421179322367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) + ((q11EdgeS002G016082E2LogK : Rat) * L2.hi))) = N3.frac (-1870200703712) 1099511627776 := root129_rdn_cert (-1870200703712 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25489576571681730406802335169604445799837813350508137826473684362471739644878084041759840542183606946532897753913448489468674157355775719242074504110800896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1870200703563 : Int)-1) * 25489576571681730406802335169604445799837813350508137826473684362471739644878084041759840542183606946532897753913448489468674157355775719242074504110800896000000000000000000000 < (-43356179992682489617060660180770095809718722005644264784421071730552509762935641390000959869596770100598761716184418266144637672796643857498925974012907072458962019030123940889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4055357900113789780661345471674452083274467260999935571665000630525346857019902289435546211671343028725647749469294154666233997119988560268515837545484840828936974107605467135 rfl
  have hInt119 : (-43356179992682489617060660180770095809718722005644264784421071730552509762935641390000959869596770100598761716184418266144637672796643857498925974012907072458962019030123940889 : Int) * 1099511627776 ≤ (-1870200703563 : Int) * 25489576571681730406802335169604445799837813350508137826473684362471739644878084041759840542183606946532897753913448489468674157355775719242074504110800896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21434218671567940626140989697929993716563346089508202254808683731946392787858181752324294330512263917807250004444154334802440160235787158973558666565316055171063025892394532864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) + ((q11EdgeS002G016082E2LogUp - q11EdgeS002G016082E2LogDown) / q11EdgeS002G016082E2LogDown)) + ((q11EdgeS002G016082E2LogK : Rat) * L2.lo))) = N3.frac (-1870200703563) 1099511627776 := root129_rup_cert (-1870200703563 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082E2LogPositive.lo = N3.frac (-58443771991) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G016082E2LogPositive.hi = N3.frac (-1870200703563) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1870200703712 : Int) * 34359738368 = (-58443771991 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) + ((q11EdgeS002G016082E2LogK : Rat) * L2.hi))) = q11EdgeS002G016082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1870200703563 : Int) * 1099511627776 = (-1870200703563 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082E2LogY * q11EdgeS002G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E2LogY) * q11EdgeS002G016082E2LogP6) / ((1 : Rat) - (q11EdgeS002G016082E2LogY ^ 2))))) + ((q11EdgeS002G016082E2LogUp - q11EdgeS002G016082E2LogDown) / q11EdgeS002G016082E2LogDown)) + ((q11EdgeS002G016082E2LogK : Rat) * L2.lo))) = q11EdgeS002G016082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082E2LogValue : QI := ⟨((-58443771991 : Rat) / 34359738368), ((-1870200703563 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G016082E2LogValue_exact : logI q11EdgeS002G016082E2LogArgument = q11EdgeS002G016082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082E2LogArgument q11EdgeS002G016082E2LogK q11EdgeS002G016082E2LogPositive q11EdgeS002G016082E2LogValue q11EdgeS002G016082E2LogK_exact q11EdgeS002G016082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E2LogArgument = N3.frac (1126250121587972421302249286589666454081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (1126250121587972421302249286589666454081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126250121587972421302249286589666454080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082E2LogPositive.lo = N3.frac (-58443771991) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G016082E2LogPositive.hi = N3.frac (-1870200703563) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G016082E2LogValue.lo = N3.frac (-58443771991) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G016082E2LogValue.hi = N3.frac (-1870200703563) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-58443771991 : Int) * 34359738368 = (-58443771991 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G016082E2LogPositive.lo = q11EdgeS002G016082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1870200703563 : Int) * 1099511627776 = (-1870200703563 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G016082E2LogPositive.hi = q11EdgeS002G016082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082E2AtanMagnitude : Rat := ((30826383931836478241 : Rat) / 13265902731250000000)
def q11EdgeS002G016082E2AtanReduced : Rat := ((13265902731250000000 : Rat) / 30826383931836478241)
def q11EdgeS002G016082E2AtanRatio : Rat := ((-4294578469336478241 : Rat) / 74918670594922956482)
def q11EdgeS002G016082E2AtanDown : Rat := ((-984805199 : Rat) / 17179869184)
def q11EdgeS002G016082E2AtanUp : Rat := ((-63027532735 : Rat) / 1099511627776)
def q11EdgeS002G016082E2AtanIndex : Nat := 2
theorem q11EdgeS002G016082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082E2AtanArgument = q11EdgeS002G016082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082E2AtanArgument = N3.frac (30826383931836478241) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (30826383931836478241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30826383931836478241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082E2AtanMagnitude = N3.frac (30826383931836478241) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30826383931836478241 : Int) * 13265902731250000000 = (30826383931836478241 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082E2AtanArgument = q11EdgeS002G016082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082E2AtanMagnitude = q11EdgeS002G016082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G016082E2AtanMagnitude = N3.frac (30826383931836478241) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (30826383931836478241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17560481200586478240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (30826383931836478241 : Int) = (13265902731250000000 : Int) * 1 * (30826383931836478241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082E2AtanMagnitude) = N3.frac (13265902731250000000) (30826383931836478241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082E2AtanReduced = N3.frac (13265902731250000000) (30826383931836478241) := rfl
  have hInt14 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 30826383931836478241 = (13265902731250000000 : Int) * 30826383931836478241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082E2AtanMagnitude) = q11EdgeS002G016082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082E2AtanIndex_exact : atIdx q11EdgeS002G016082E2AtanReduced = q11EdgeS002G016082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G016082E2AtanReduced = N3.frac (13265902731250000000) (30826383931836478241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (30826383931836478241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30826383931836478240 rfl
  have hInt12 : (1 : Int) * 30826383931836478241 ≤ (13265902731250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75300837918163521759 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G016082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (30826383931836478241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30826383931836478240 rfl
  have hInt24 : (3 : Int) * 30826383931836478241 ≤ (13265902731250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13648070054490565277 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G016082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (30826383931836478241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30826383931836478240 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (13265902731250000000 : Int) * 8 < (5 : Int) * 30826383931836478241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48004697809182391204 rfl
  have hBridge37 : q11EdgeS002G016082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G016082E2AtanIndex]
theorem q11EdgeS002G016082E2AtanRatio_exact : (q11EdgeS002G016082E2AtanReduced - (q11EdgeS002G016082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082E2AtanReduced * ((q11EdgeS002G016082E2AtanIndex : Rat) / 4)) = q11EdgeS002G016082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G016082E2AtanReduced = N3.frac (13265902731250000000) (30826383931836478241) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G016082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G016082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G016082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61652767863672956482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 2 - (1 : Int) * 30826383931836478241) * (61652767863672956482 : Int) = (-4294578469336478241 : Int) * 30826383931836478241 * 2 := rfl
  have hBridge16 : (q11EdgeS002G016082E2AtanReduced - ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4294578469336478241) (61652767863672956482) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (1 : Int) * (30826383931836478241 : Int) = (6632951365625000000 : Int) * 30826383931836478241 * 2 := rfl
  have hBridge22 : (q11EdgeS002G016082E2AtanReduced * ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6632951365625000000) (30826383931836478241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30826383931836478241 + (6632951365625000000 : Int) * 1) * (30826383931836478241 : Int) = (37459335297461478241 : Int) * 1 * 30826383931836478241 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082E2AtanReduced * ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37459335297461478241) (30826383931836478241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61652767863672956482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30826383931836478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74918670594922956482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37459335297461478241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4294578469336478241 : Int) * 30826383931836478241 * (74918670594922956482 : Int) = (-4294578469336478241 : Int) * 61652767863672956482 * (37459335297461478241 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082E2AtanReduced - ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082E2AtanReduced * ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4294578469336478241) (74918670594922956482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082E2AtanRatio = N3.frac (-4294578469336478241) (74918670594922956482) := rfl
  have hInt35 : (74918670594922956482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74918670594922956482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4294578469336478241 : Int) * 74918670594922956482 = (-4294578469336478241 : Int) * 74918670594922956482 := rfl
  have hBridge38 : ((q11EdgeS002G016082E2AtanReduced - ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082E2AtanReduced * ((q11EdgeS002G016082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082E2AtanDown_exact : rdn q11EdgeS002G016082E2AtanRatio = q11EdgeS002G016082E2AtanDown := by
  have hBridge1 : q11EdgeS002G016082E2AtanRatio = N3.frac (-4294578469336478241) (74918670594922956482) := rfl
  have hInt2 : 0 < (74918670594922956482 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-63027532736 : Int) * 74918670594922956482 ≤ (-4294578469336478241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27193541650043172736 rfl
  have hInt4 : (-4294578469336478241 : Int) * 1099511627776 < ((-63027532736 : Int)+1) * 74918670594922956482 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47725128944879783745 rfl
  have hBridge5 : (rdn q11EdgeS002G016082E2AtanRatio) = N3.frac (-63027532736) 1099511627776 := root129_rdn_cert (-63027532736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-63027532736 : Int) * 17179869184 = (-984805199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082E2AtanRatio) = q11EdgeS002G016082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082E2AtanUp_exact : rup q11EdgeS002G016082E2AtanRatio = q11EdgeS002G016082E2AtanUp := by
  have hBridge1 : q11EdgeS002G016082E2AtanRatio = N3.frac (-4294578469336478241) (74918670594922956482) := rfl
  have hInt2 : 0 < (74918670594922956482 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-63027532735 : Int)-1) * 74918670594922956482 < (-4294578469336478241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27193541650043172735 rfl
  have hInt4 : (-4294578469336478241 : Int) * 1099511627776 ≤ (-63027532735 : Int) * 74918670594922956482 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47725128944879783746 rfl
  have hBridge5 : (rup q11EdgeS002G016082E2AtanRatio) = N3.frac (-63027532735) 1099511627776 := root129_rup_cert (-63027532735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082E2AtanUp = N3.frac (-63027532735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-63027532735 : Int) * 1099511627776 = (-63027532735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082E2AtanRatio) = q11EdgeS002G016082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082E2AtanH0 : Rat := ((1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939 : Rat) / (495 * 2 ^ 340))
def q11EdgeS002G016082E2AtanH1 : Rat := ((1249647964637526220925760081874273020192855407907063969138282395703192576330771825581 : Rat) / (495 * 2 ^ 272))
def q11EdgeS002G016082E2AtanH2 : Rat := ((2539430786958805549495577767001915553589487697996472462070487859 : Rat) / (495 * 2 ^ 204))
def q11EdgeS002G016082E2AtanH3 : Rat := ((8602134574642171714579556018594080697964415 : Rat) / (693 * 2 ^ 136))
def q11EdgeS002G016082E2AtanH4 : Rat := ((3237898385453084218007 : Rat) / (99 * 2 ^ 68))
def q11EdgeS002G016082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082E2AtanP1 : Rat := ((969841279977429601 : Rat) / (1 * 2 ^ 68))
def q11EdgeS002G016082E2AtanP2 : Rat := ((940592108348258990687967982911019201 : Rat) / (1 * 2 ^ 136))
def q11EdgeS002G016082E2AtanP3 : Rat := ((912225054297144646118655512770276266128890395136768801 : Rat) / (1 * 2 ^ 204))
def q11EdgeS002G016082E2AtanP4 : Rat := ((884713514287022980483580675160569223629288975132390387380400748590678401 : Rat) / (1 * 2 ^ 272))
def q11EdgeS002G016082E2AtanP5 : Rat := ((858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001 : Rat) / (1 * 2 ^ 340))
def q11EdgeS002G016082E2AtanP6 : Rat := ((832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS002G016082E2AtanH6_exact : hsum (-q11EdgeS002G016082E2AtanDown ^ 2) 6 0 = q11EdgeS002G016082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge8 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (-969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082E2AtanH5_exact : hsum (-q11EdgeS002G016082E2AtanDown ^ 2) 5 1 = q11EdgeS002G016082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge8 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (-969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-969841279977429601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH6)) = q11EdgeS002G016082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E2AtanDown ^ 2) 5 0 q11EdgeS002G016082E2AtanH6 q11EdgeS002G016082E2AtanH5 q11EdgeS002G016082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53a4756f1e7f1e9f : q11EdgeS002G016082E2AtanH4 = N3.frac (3237898385453084218007) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanH4_exact : hsum (-q11EdgeS002G016082E2AtanDown ^ 2) 4 2 = q11EdgeS002G016082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge8 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (-969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E2AtanH4 = N3.frac (3237898385453084218007) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_53a4756f1e7f1e9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-969841279977429601 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-969841279977429601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH5) = N3.frac (-969841279977429601) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-969841279977429601 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3237898385453084218007 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH5)) = N3.frac (3237898385453084218007) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3237898385453084218007 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3237898385453084218007 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH5)) = q11EdgeS002G016082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E2AtanDown ^ 2) 4 1 q11EdgeS002G016082E2AtanH5 q11EdgeS002G016082E2AtanH4 q11EdgeS002G016082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7f54de7cce42f558 : q11EdgeS002G016082E2AtanH3 = N3.frac (8602134574642171714579556018594080697964415) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanH3_exact : hsum (-q11EdgeS002G016082E2AtanDown ^ 2) 3 3 = q11EdgeS002G016082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge8 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (-969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E2AtanH3 = N3.frac (8602134574642171714579556018594080697964415) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_7f54de7cce42f558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E2AtanH4 = N3.frac (3237898385453084218007) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_53a4756f1e7f1e9f
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-969841279977429601 : Int) * (3237898385453084218007 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-3140247514584671919458576022378979025207 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH4) = N3.frac (-3140247514584671919458576022378979025207) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-3140247514584671919458576022378979025207 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8602134574642171714579556018594080697964415 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH4)) = N3.frac (8602134574642171714579556018594080697964415) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8602134574642171714579556018594080697964415 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8602134574642171714579556018594080697964415 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH4)) = q11EdgeS002G016082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E2AtanDown ^ 2) 3 2 q11EdgeS002G016082E2AtanH4 q11EdgeS002G016082E2AtanH3 q11EdgeS002G016082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_55344ccc89c3a567 : q11EdgeS002G016082E2AtanH2 = N3.frac (2539430786958805549495577767001915553589487697996472462070487859) (((495 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanH2_exact : hsum (-q11EdgeS002G016082E2AtanDown ^ 2) 2 4 = q11EdgeS002G016082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge8 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (-969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E2AtanH2 = N3.frac (2539430786958805549495577767001915553589487697996472462070487859) (((495 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_55344ccc89c3a567
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E2AtanH3 = N3.frac (8602134574642171714579556018594080697964415) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_7f54de7cce42f558
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-969841279977429601 : Int) * (8602134574642171714579556018594080697964415 : Int) * (((99 * 2 ^ 204 : Nat) : Int) : Int) = (-1191815029487009392578037453297201761136368831094277809378345 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH3) = N3.frac (-1191815029487009392578037453297201761136368831094277809378345) (((99 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 204 : Nat) : Int) + (-1191815029487009392578037453297201761136368831094277809378345 : Int) * 5) * (((495 * 2 ^ 204 : Nat) : Int) : Int) = (2539430786958805549495577767001915553589487697996472462070487859 : Int) * 5 * ((99 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH3)) = N3.frac (2539430786958805549495577767001915553589487697996472462070487859) (((495 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2539430786958805549495577767001915553589487697996472462070487859 : Int) * ((495 * 2 ^ 204 : Nat) : Int) = (2539430786958805549495577767001915553589487697996472462070487859 : Int) * ((495 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH3)) = q11EdgeS002G016082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E2AtanDown ^ 2) 2 3 q11EdgeS002G016082E2AtanH3 q11EdgeS002G016082E2AtanH2 q11EdgeS002G016082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_368eb08052e98325 : q11EdgeS002G016082E2AtanH1 = N3.frac (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581) (((495 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanH1_exact : hsum (-q11EdgeS002G016082E2AtanDown ^ 2) 1 5 = q11EdgeS002G016082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge8 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (-969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E2AtanH1 = N3.frac (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581) (((495 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_368eb08052e98325
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E2AtanH2 = N3.frac (2539430786958805549495577767001915553589487697996472462070487859) (((495 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_55344ccc89c3a567
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-969841279977429601 : Int) * (2539430786958805549495577767001915553589487697996472462070487859 : Int) * (((495 * 2 ^ 272 : Nat) : Int) : Int) = (-2462844804838219315299350258073150104008375075760331668549821511335576242897714259 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((495 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH2) = N3.frac (-2462844804838219315299350258073150104008375075760331668549821511335576242897714259) (((495 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 272 : Nat) : Int) + (-2462844804838219315299350258073150104008375075760331668549821511335576242897714259 : Int) * 3) * (((495 * 2 ^ 272 : Nat) : Int) : Int) = (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581 : Int) * 3 * ((495 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH2)) = N3.frac (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581) (((495 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581 : Int) * ((495 * 2 ^ 272 : Nat) : Int) = (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581 : Int) * ((495 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH2)) = q11EdgeS002G016082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E2AtanDown ^ 2) 1 4 q11EdgeS002G016082E2AtanH2 q11EdgeS002G016082E2AtanH1 q11EdgeS002G016082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48ebd52c129deec1 : q11EdgeS002G016082E2AtanH0 = N3.frac (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939) (((495 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanH0_exact : hsum (-q11EdgeS002G016082E2AtanDown ^ 2) 0 6 = q11EdgeS002G016082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge8 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (-969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E2AtanH0 = N3.frac (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939) (((495 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_48ebd52c129deec1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E2AtanH1 = N3.frac (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581) (((495 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_368eb08052e98325
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-969841279977429601 : Int) * (1249647964637526220925760081874273020192855407907063969138282395703192576330771825581 : Int) * (((495 * 2 ^ 340 : Nat) : Int) : Int) = (-1211960181545248112964795085598593190547129725758821237365182106948276068469436508687790307598678423181 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((495 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH1) = N3.frac (-1211960181545248112964795085598593190547129725758821237365182106948276068469436508687790307598678423181) (((495 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 340 : Nat) : Int) + (-1211960181545248112964795085598593190547129725758821237365182106948276068469436508687790307598678423181 : Int) * 1) * (((495 * 2 ^ 340 : Nat) : Int) : Int) = (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939 : Int) * 1 * ((495 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH1)) = N3.frac (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939) (((495 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939 : Int) * ((495 * 2 ^ 340 : Nat) : Int) = (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939 : Int) * ((495 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082E2AtanDown ^ 2)) * q11EdgeS002G016082E2AtanH1)) = q11EdgeS002G016082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E2AtanDown ^ 2) 0 5 q11EdgeS002G016082E2AtanH1 q11EdgeS002G016082E2AtanH0 q11EdgeS002G016082E2AtanH1_exact hBridge33
theorem q11EdgeS002G016082E2AtanP0_exact : (q11EdgeS002G016082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1273b6cd7a67d7c2 : q11EdgeS002G016082E2AtanP1 = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanP1_exact : (q11EdgeS002G016082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G016082E2AtanP1 = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_1273b6cd7a67d7c2
  have hBridge2 : q11EdgeS002G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge10 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (969841279977429601 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E2AtanP0 * (q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (969841279977429601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (969841279977429601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E2AtanP0 * (q11EdgeS002G016082E2AtanDown ^ 2)) = q11EdgeS002G016082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2AtanDown ^ 2) 0 q11EdgeS002G016082E2AtanP0 q11EdgeS002G016082E2AtanP1 q11EdgeS002G016082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee752aba89fbae3d : q11EdgeS002G016082E2AtanP2 = N3.frac (940592108348258990687967982911019201) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanP2_exact : (q11EdgeS002G016082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G016082E2AtanP2 = N3.frac (940592108348258990687967982911019201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_ee752aba89fbae3d
  have hBridge2 : q11EdgeS002G016082E2AtanP1 = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_1273b6cd7a67d7c2
  have hBridge3 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge10 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (969841279977429601 : Int) * (969841279977429601 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (940592108348258990687967982911019201 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E2AtanP1 * (q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (940592108348258990687967982911019201) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (940592108348258990687967982911019201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (940592108348258990687967982911019201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E2AtanP1 * (q11EdgeS002G016082E2AtanDown ^ 2)) = q11EdgeS002G016082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2AtanDown ^ 2) 1 q11EdgeS002G016082E2AtanP1 q11EdgeS002G016082E2AtanP2 q11EdgeS002G016082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_805afa041270e282 : q11EdgeS002G016082E2AtanP3 = N3.frac (912225054297144646118655512770276266128890395136768801) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanP3_exact : (q11EdgeS002G016082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G016082E2AtanP3 = N3.frac (912225054297144646118655512770276266128890395136768801) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_805afa041270e282
  have hBridge2 : q11EdgeS002G016082E2AtanP2 = N3.frac (940592108348258990687967982911019201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_ee752aba89fbae3d
  have hBridge3 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge10 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (940592108348258990687967982911019201 : Int) * (969841279977429601 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (912225054297144646118655512770276266128890395136768801 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E2AtanP2 * (q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (912225054297144646118655512770276266128890395136768801) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (912225054297144646118655512770276266128890395136768801 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (912225054297144646118655512770276266128890395136768801 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E2AtanP2 * (q11EdgeS002G016082E2AtanDown ^ 2)) = q11EdgeS002G016082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2AtanDown ^ 2) 2 q11EdgeS002G016082E2AtanP2 q11EdgeS002G016082E2AtanP3 q11EdgeS002G016082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_89629070e0c938c8 : q11EdgeS002G016082E2AtanP4 = N3.frac (884713514287022980483580675160569223629288975132390387380400748590678401) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanP4_exact : (q11EdgeS002G016082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G016082E2AtanP4 = N3.frac (884713514287022980483580675160569223629288975132390387380400748590678401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_89629070e0c938c8
  have hBridge2 : q11EdgeS002G016082E2AtanP3 = N3.frac (912225054297144646118655512770276266128890395136768801) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_805afa041270e282
  have hBridge3 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge10 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (912225054297144646118655512770276266128890395136768801 : Int) * (969841279977429601 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (884713514287022980483580675160569223629288975132390387380400748590678401 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E2AtanP3 * (q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (884713514287022980483580675160569223629288975132390387380400748590678401) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (884713514287022980483580675160569223629288975132390387380400748590678401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (884713514287022980483580675160569223629288975132390387380400748590678401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E2AtanP3 * (q11EdgeS002G016082E2AtanDown ^ 2)) = q11EdgeS002G016082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2AtanDown ^ 2) 3 q11EdgeS002G016082E2AtanP3 q11EdgeS002G016082E2AtanP4 q11EdgeS002G016082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_463be69311cf6bd5 : q11EdgeS002G016082E2AtanP5 = N3.frac (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanP5_exact : (q11EdgeS002G016082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G016082E2AtanP5 = N3.frac (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_463be69311cf6bd5
  have hBridge2 : q11EdgeS002G016082E2AtanP4 = N3.frac (884713514287022980483580675160569223629288975132390387380400748590678401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_89629070e0c938c8
  have hBridge3 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge10 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (884713514287022980483580675160569223629288975132390387380400748590678401 : Int) * (969841279977429601 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E2AtanP4 * (q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E2AtanP4 * (q11EdgeS002G016082E2AtanDown ^ 2)) = q11EdgeS002G016082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2AtanDown ^ 2) 4 q11EdgeS002G016082E2AtanP4 q11EdgeS002G016082E2AtanP5 q11EdgeS002G016082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_266a478253e741be : q11EdgeS002G016082E2AtanP6 = N3.frac (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanP6_exact : (q11EdgeS002G016082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G016082E2AtanP6 = N3.frac (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_266a478253e741be
  have hBridge2 : q11EdgeS002G016082E2AtanP5 = N3.frac (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_463be69311cf6bd5
  have hBridge3 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-984805199 : Int) * (-984805199 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (969841279977429601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E2AtanDown ^ 2) = (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanDown) := pow_two q11EdgeS002G016082E2AtanDown
  have hBridge10 : (q11EdgeS002G016082E2AtanDown ^ 2) = N3.frac (969841279977429601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (858031687109456317763460591789307032586172428687852382501664580059201526818602980808748001 : Int) * (969841279977429601 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E2AtanP5 * (q11EdgeS002G016082E2AtanDown ^ 2)) = N3.frac (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E2AtanP5 * (q11EdgeS002G016082E2AtanDown ^ 2)) = q11EdgeS002G016082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E2AtanDown ^ 2) 5 q11EdgeS002G016082E2AtanP5 q11EdgeS002G016082E2AtanP6 q11EdgeS002G016082E2AtanP5_exact hBridge19
def q11EdgeS002G016082E2AtanSeries : QI := ⟨((-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713 : Rat) / (6435 * 2 ^ 442)), ((-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463 : Rat) / (6435 * 2 ^ 442))⟩
def q11EdgeS002G016082E2AtanShifted : QI := ⟨((2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911 : Rat) / (613689422607421875 * 2 ^ 442)), ((566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757 : Rat) / (122737884521484375 * 2 ^ 442))⟩
def q11EdgeS002G016082E2AtanPositive : QI := ⟨((1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147 : Rat) / (122737884521484375 * 2 ^ 442)), ((8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729 : Rat) / (613689422607421875 * 2 ^ 442))⟩
def q11EdgeS002G016082E2AtanValue : QI := ⟨((1280281522307 : Rat) / 1099511627776), ((1280281522309 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_365eaff2e9f3e0b6 : q11EdgeS002G016082E2AtanSeries.lo = N3.frac (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713) (((6435 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a9e01f6d8df2e67 : q11EdgeS002G016082E2AtanSeries.hi = N3.frac (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463) (((6435 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanSeries_exact : atser q11EdgeS002G016082E2AtanRatio = q11EdgeS002G016082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082E2AtanRatio q11EdgeS002G016082E2AtanDown q11EdgeS002G016082E2AtanUp q11EdgeS002G016082E2AtanH0 q11EdgeS002G016082E2AtanP6 q11EdgeS002G016082E2AtanSeries
    q11EdgeS002G016082E2AtanDown_exact q11EdgeS002G016082E2AtanUp_exact q11EdgeS002G016082E2AtanH0_exact q11EdgeS002G016082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E2AtanDown = N3.frac (-984805199) (17179869184) := rfl
  have hBridge5 : q11EdgeS002G016082E2AtanUp = N3.frac (-63027532735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082E2AtanH0 = N3.frac (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939) (((495 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_48ebd52c129deec1
  have hBridge7 : q11EdgeS002G016082E2AtanP6 = N3.frac (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_266a478253e741be
  have hInt8 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-984805199 : Int) * 1 < (0 : Int) * 17179869184 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984805198 rfl
  have hBridge11 : q11EdgeS002G016082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-984805199 : Int) * (1107461687196467836112969133795781324479667391405392698538129422870128700165710231454846568861846843885939 : Int) * (((495 * 2 ^ 374 : Nat) : Int) : Int) = (-1090634027244393259440331954288612052614682416846798646156989555377372245722303597464226234762458284600614090196861 : Int) * 17179869184 * ((495 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanH0) = N3.frac (-1090634027244393259440331954288612052614682416846798646156989555377372245722303597464226234762458284600614090196861) (((495 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G016082E2AtanDown) = N3.frac (984805199) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-984805199) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (984805199 : Int) * (832154549687428497791097771805506929618914394880359561498180103729115296811604620637666526587838494926977601 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (819510126903683409565433101591378841119233984814117079152767995190792031970496353936396690611975079976422666821347599 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G016082E2AtanDown) * q11EdgeS002G016082E2AtanP6) = N3.frac (819510126903683409565433101591378841119233984814117079152767995190792031970496353936396690611975079976422666821347599) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (819510126903683409565433101591378841119233984814117079152767995190792031970496353936396690611975079976422666821347599 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (819510126903683409565433101591378841119233984814117079152767995190792031970496353936396690611975079976422666821347599 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G016082E2AtanDown) * q11EdgeS002G016082E2AtanP6) / (13 : Rat)) = N3.frac (819510126903683409565433101591378841119233984814117079152767995190792031970496353936396690611975079976422666821347599) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-1090634027244393259440331954288612052614682416846798646156989555377372245722303597464226234762458284600614090196861 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (819510126903683409565433101591378841119233984814117079152767995190792031970496353936396690611975079976422666821347599 : Int) * ((495 * 2 ^ 374 : Nat) : Int)) * (((6435 * 2 ^ 442 : Nat) : Int) : Int) = (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713 : Int) * ((495 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanH0) - (((-q11EdgeS002G016082E2AtanDown) * q11EdgeS002G016082E2AtanP6) / (13 : Rat))) = N3.frac (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713) (((6435 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-1090634027244393259440331954288612052614682416846798646156989555377372245722303597464226234762458284600614090196861 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (819510126903683409565433101591378841119233984814117079152767995190792031970496353936396690611975079976422666821347599 : Int) * ((495 * 2 ^ 374 : Nat) : Int)) * (((6435 * 2 ^ 442 : Nat) : Int) : Int) = (-4184678529960550141994539126809794335305916118587244873497208522705498002587436187658789542539743344981374087906134244698032263413832703 : Int) * ((495 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanH0) + (((-q11EdgeS002G016082E2AtanDown) * q11EdgeS002G016082E2AtanP6) / (13 : Rat))) = N3.frac (-4184678529960550141994539126809794335305916118587244873497208522705498002587436187658789542539743344981374087906134244698032263413832703) (((6435 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-63027532735 : Int) * 17179869184 - (-984805199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge44 : (q11EdgeS002G016082E2AtanUp - q11EdgeS002G016082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-4184678529960550141994539126809794335305916118587244873497208522705498002587436187658789542539743344981374087906134244698032263413832703 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 442 : Nat) : Int)) * (((6435 * 2 ^ 442 : Nat) : Int) : Int) = (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463 : Int) * ((6435 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanH0) + (((-q11EdgeS002G016082E2AtanDown) * q11EdgeS002G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G016082E2AtanUp - q11EdgeS002G016082E2AtanDown)) = N3.frac (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463) (((6435 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G016082E2AtanSeries.lo = N3.frac (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713) (((6435 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_365eaff2e9f3e0b6
  have hBridge53 : q11EdgeS002G016082E2AtanSeries.hi = N3.frac (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463) (((6435 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7a9e01f6d8df2e67
  have hInt54 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713 : Int) * ((6435 * 2 ^ 442 : Nat) : Int) = (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713 : Int) * ((6435 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanH0) - (((-q11EdgeS002G016082E2AtanDown) * q11EdgeS002G016082E2AtanP6) / (13 : Rat))) = q11EdgeS002G016082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463 : Int) * ((6435 * 2 ^ 442 : Nat) : Int) = (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463 : Int) * ((6435 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G016082E2AtanDown * q11EdgeS002G016082E2AtanH0) + (((-q11EdgeS002G016082E2AtanDown) * q11EdgeS002G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G016082E2AtanUp - q11EdgeS002G016082E2AtanDown)) = q11EdgeS002G016082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6961cf11e27901ae : q11EdgeS002G016082E2AtanShifted.lo = N3.frac (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1d44743b6b87318 : q11EdgeS002G016082E2AtanShifted.hi = N3.frac (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanShifted_exact : atanS q11EdgeS002G016082E2AtanReduced = q11EdgeS002G016082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082E2AtanReduced q11EdgeS002G016082E2AtanRatio q11EdgeS002G016082E2AtanIndex q11EdgeS002G016082E2AtanSeries q11EdgeS002G016082E2AtanShifted
    q11EdgeS002G016082E2AtanIndex_exact q11EdgeS002G016082E2AtanRatio_exact q11EdgeS002G016082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G016082E2AtanSeries.lo = N3.frac (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713) (((6435 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_365eaff2e9f3e0b6
  have hBridge9 : q11EdgeS002G016082E2AtanSeries.hi = N3.frac (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463) (((6435 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7a9e01f6d8df2e67
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 442 : Nat) : Int) + (-4184678529960550953309564761456369805084686694052297581538853488681406363827751426542901193331133742014097793761463421356472416547955713 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) = (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G016082E2AtanSeries.lo) = N3.frac (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 442 : Nat) : Int) + (-4184678529894083030132582099712050975818558592941998246389784309485236830750079917868076050189976273587943340124974097051453742934334463 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) = (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G016082E2AtanSeries.hi) = N3.frac (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G016082E2AtanShifted.lo = N3.frac (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6961cf11e27901ae
  have hBridge21 : q11EdgeS002G016082E2AtanShifted.hi = N3.frac (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b1d44743b6b87318
  have hInt22 : (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911 : Int) * ((613689422607421875 * 2 ^ 442 : Nat) : Int) = (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911 : Int) * ((613689422607421875 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G016082E2AtanSeries.lo) = q11EdgeS002G016082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757 : Int) * ((122737884521484375 * 2 ^ 442 : Nat) : Int) = (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757 : Int) * ((122737884521484375 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G016082E2AtanSeries.hi) = q11EdgeS002G016082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G016082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0cdb5f9f16c84888 : q11EdgeS002G016082E2AtanPositive.lo = N3.frac (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d05c45c2c7b2b0 : q11EdgeS002G016082E2AtanPositive.hi = N3.frac (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E2AtanPositive_exact : atanP q11EdgeS002G016082E2AtanMagnitude = q11EdgeS002G016082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082E2AtanMagnitude q11EdgeS002G016082E2AtanReduced q11EdgeS002G016082E2AtanShifted q11EdgeS002G016082E2AtanPositive
    q11EdgeS002G016082E2AtanReduced_exact q11EdgeS002G016082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E2AtanMagnitude = N3.frac (30826383931836478241) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (30826383931836478241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17560481200586478240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082E2AtanShifted.lo = N3.frac (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6961cf11e27901ae
  have hBridge24 : q11EdgeS002G016082E2AtanShifted.hi = N3.frac (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b1d44743b6b87318
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 442 : Nat) : Int) - (566469581401990608070724002542502528647207525888601223628246248068280987955183801554840115492352334118150963745185581801536358512827359577542459581757 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) = (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082E2AtanShifted.hi) = N3.frac (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 442 : Nat) : Int) - (2832347907003614165226775222816384114799440793032813767652171986373735718263120987550052210146165636040269916397558313450372549573809793015446399976911 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) = (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082E2AtanShifted.lo) = N3.frac (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082E2AtanPositive.lo = N3.frac (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0cdb5f9f16c84888
  have hBridge46 : q11EdgeS002G016082E2AtanPositive.hi = N3.frac (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b3d05c45c2c7b2b0
  have hInt47 : (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147 : Int) * ((122737884521484375 * 2 ^ 442 : Nat) : Int) = (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147 : Int) * ((122737884521484375 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082E2AtanShifted.hi) = q11EdgeS002G016082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729 : Int) * ((613689422607421875 * 2 ^ 442 : Nat) : Int) = (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729 : Int) * ((613689422607421875 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082E2AtanShifted.lo) = q11EdgeS002G016082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082E2AtanValue_exact : atanI q11EdgeS002G016082E2AtanArgument = q11EdgeS002G016082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082E2AtanArgument q11EdgeS002G016082E2AtanMagnitude q11EdgeS002G016082E2AtanPositive q11EdgeS002G016082E2AtanValue
    q11EdgeS002G016082E2AtanMagnitude_exact q11EdgeS002G016082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E2AtanArgument = N3.frac (30826383931836478241) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (30826383931836478241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30826383931836478241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082E2AtanPositive.lo = N3.frac (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147) (((122737884521484375 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0cdb5f9f16c84888
  have hBridge10 : q11EdgeS002G016082E2AtanPositive.hi = N3.frac (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729) (((613689422607421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b3d05c45c2c7b2b0
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1280281522307 : Int) * ((122737884521484375 * 2 ^ 442 : Nat) : Int) ≤ (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 338363275991702783477385836177889052504777388248315754933222303615022040159610232095972565943066678433189177193286574573869737535349210521942016131072 rfl
  have hInt13 : (1623089125785677610611178144294804193851428611968444369845776176739499920502501437737657009822453460038062128386364142292373217860773357853257902398147 : Int) * 1099511627776 < ((1280281522307 : Int)+1) * ((122737884521484375 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1055553089763566249443480982178419043715025157067573281099749266795531718881733586987014567125694117274366482379887799232337192589450789478057983868927 rfl
  have hBridge14 : (rdn q11EdgeS002G016082E2AtanPositive.lo) = N3.frac (1280281522307) 1099511627776 := root129_rdn_cert (1280281522307 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1280281522309 : Int)-1) * ((613689422607421875 * 2 ^ 442 : Nat) : Int) < (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1691901498483763473759142301832686973843710728961251825548954841423712063265845800896269119686211680528611579054112581728633814867308408024032245448703 rfl
  have hInt17 : (8115445628934726928217583420514031223516761566711321902123435201298066049926129498172697260403896930217870222586909326911864223783523153483710583175729 : Int) * 1099511627776 ≤ (1280281522309 : Int) * ((613689422607421875 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5277680330292581690845191789948853507255301997618193354615903010629056731940873294518666545657592298009166718811759287302400835756691591975967754551296 rfl
  have hBridge18 : (rup q11EdgeS002G016082E2AtanPositive.hi) = N3.frac (1280281522309) 1099511627776 := root129_rup_cert (1280281522309 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082E2AtanValue.lo = N3.frac (1280281522307) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082E2AtanValue.hi = N3.frac (1280281522309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280281522307 : Int) * 1099511627776 = (1280281522307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082E2AtanPositive.lo) = q11EdgeS002G016082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1280281522309 : Int) * 1099511627776 = (1280281522309 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082E2AtanPositive.hi) = q11EdgeS002G016082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082E2 : EV := ⟨⟨((-582215040721 : Rat) / 1099511627776), ((-291107520345 : Rat) / 549755813888)⟩, ⟨((-58443771991 : Rat) / 68719476736), ((-1870200703563 : Rat) / 2199023255552)⟩, ⟨((1280281522307 : Rat) / 1099511627776), ((1280281522309 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082E2AtU_exact : edge q11EdgeS002G016082E2U q11EdgeS002G016082Y = q11EdgeS002G016082E2 := by
  refine q11Edge082_exact q11EdgeS002G016082E2U q11EdgeS002G016082Y q11EdgeS002G016082E2LogArgument q11EdgeS002G016082E2AtanArgument q11EdgeS002G016082E2LogValue q11EdgeS002G016082E2AtanValue q11EdgeS002G016082E2
    q11EdgeS002G016082E2LogArgument_exact q11EdgeS002G016082E2AtanArgument_exact q11EdgeS002G016082E2LogValue_exact q11EdgeS002G016082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E2U = N3.frac (30826383931836478241) (78554548910875045000) := rfl
  have hBridge5 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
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
  have hInt17 : 0 < (78554548910875045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78554548910875044999 rfl
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (30826383931836478241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30826383931836478241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082E2LogValue.lo = N3.frac (-58443771991) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G016082E2LogValue.hi = N3.frac (-1870200703563) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-58443771991 : Int) * (68719476736 : Int) = (-58443771991 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.lo) = N3.frac (-58443771991) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1870200703563 : Int) * (2199023255552 : Int) = (-1870200703563 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.hi) = N3.frac (-1870200703563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082E2AtanValue.lo = N3.frac (1280281522307) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082E2AtanValue.hi = N3.frac (1280281522309) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-58443771991 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-127163248727 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.lo) - (1 : Rat)) = N3.frac (-127163248727) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30826383931836478241 : Int) * (-127163248727 : Int) * (5398227496387851792280453120000 : Int) = (-3919983127278118296452006449207 : Int) * 78554548910875045000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3919983127278118296452006449207) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1280281522307 : Int) * (1079645499277570358456090624 : Int) = (212301126794266738762421875 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.lo) = N3.frac (212301126794266738762421875) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3919983127278118296452006449207 : Int) * 1079645499277570358456090624 + (212301126794266738762421875 : Int) * 5398227496387851792280453120000) * (5398227496387851792280453120000 : Int) = (-2858477493306784602639897074207 : Int) * 5398227496387851792280453120000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.lo)) = N3.frac (-2858477493306784602639897074207) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1870200703563 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4069223959115 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4069223959115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30826383931836478241 : Int) * (-4069223959115 : Int) * (34548655976882251470594899968000 : Int) = (-25087892013661330856124114223343 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.hi) - (1 : Rat))) = N3.frac (-25087892013661330856124114223343) (34548655976882251470594899968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1280281522309 : Int) * (1079645499277570358456090624 : Int) = (212301126794598386330703125 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.hi) = N3.frac (212301126794598386330703125) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25087892013661330856124114223343 : Int) * 1079645499277570358456090624 + (212301126794598386330703125 : Int) * 34548655976882251470594899968000) * (34548655976882251470594899968000 : Int) = (-18294255956234182493541614223343 : Int) * 34548655976882251470594899968000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.hi)) = N3.frac (-18294255956234182493541614223343) (34548655976882251470594899968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5398227496387851792280453120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-582215040721 : Int) * 5398227496387851792280453120000 ≤ (-2858477493306784602639897074207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3872128259070267890693065146368 rfl
  have hInt80 : (-2858477493306784602639897074207 : Int) * 1099511627776 < ((-582215040721 : Int)+1) * 5398227496387851792280453120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526099237317583901587387973631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.lo))) = N3.frac (-582215040721) 1099511627776 := root129_rdn_cert (-582215040721 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34548655976882251470594899968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-582215040690 : Int)-1) * 34548655976882251470594899968000 < (-18294255956234182493541614223343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10030986741521412943698651512831 rfl
  have hInt84 : (-18294255956234182493541614223343 : Int) * 1099511627776 ≤ (-582215040690 : Int) * 34548655976882251470594899968000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24517669235360838526896248455168 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.hi))) = N3.frac (-582215040690) 1099511627776 := root129_rup_cert (-582215040690 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082E2.g.lo = N3.frac (-582215040721) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-582215040721 : Int) * 1099511627776 = (-582215040721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.lo))) = q11EdgeS002G016082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082E2.g.hi = N3.frac (-291107520345) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-582215040690 : Int) * 549755813888 = (-291107520345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E2AtanValue.hi))) = q11EdgeS002G016082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082E2.l.lo = N3.frac (-58443771991) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-58443771991 : Int) * 68719476736 = (-58443771991 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.lo) = q11EdgeS002G016082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082E2.l.hi = N3.frac (-1870200703563) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1870200703563 : Int) * 2199023255552 = (-1870200703563 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E2LogValue.hi) = q11EdgeS002G016082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082E2.a.lo = N3.frac (1280281522307) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1280281522307 : Int) * 1099511627776 = (1280281522307 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082E2AtanValue.lo = q11EdgeS002G016082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082E2.a.hi = N3.frac (1280281522309) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1280281522309 : Int) * 1099511627776 = (1280281522309 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082E2AtanValue.hi = q11EdgeS002G016082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082E2_exact : edge (q11EdgeS002G016082X - 2) q11EdgeS002G016082Y = q11EdgeS002G016082E2 := by
  rw [q11EdgeS002G016082E2U_exact]
  exact q11EdgeS002G016082E2AtU_exact

end Li2Lean.P0.Q11Data
end
