/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082E2U : Rat := ((505775303208678291881 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082E2LogArgument : Rat := ((262590894129716012735442059388371830518161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082E2AtanArgument : Rat := ((505775303208678291881 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082E2U_exact : q11EdgeS000G037082X - 2 = q11EdgeS000G037082E2U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 1 - (2 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (505775303208678291881 : Int) * 1251034646447456845000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082X - (2 : Rat)) = N3.frac (505775303208678291881) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082E2U = N3.frac (505775303208678291881) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (505775303208678291881 : Int) * 1251034646447456845000 = (505775303208678291881 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X - (2 : Rat)) = q11EdgeS000G037082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082E2LogArgument_exact : q11EdgeS000G037082E2U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082E2LogArgument := by
  have hBridge1 : q11EdgeS000G037082E2U = N3.frac (505775303208678291881) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505775303208678291881 : Int) * (505775303208678291881 : Int) * (1565087686611913347569921368137354025000000 : Int) = (255808657335830461654817059388371830518161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082E2U * q11EdgeS000G037082E2U) = N3.frac (255808657335830461654817059388371830518161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2U ^ 2) = (q11EdgeS000G037082E2U * q11EdgeS000G037082E2U) := pow_two q11EdgeS000G037082E2U
  have hBridge8 : (q11EdgeS000G037082E2U ^ 2) = N3.frac (255808657335830461654817059388371830518161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((255808657335830461654817059388371830518161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (262590894129716012735442059388371830518161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082E2U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (262590894129716012735442059388371830518161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082E2LogArgument = N3.frac (262590894129716012735442059388371830518161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262590894129716012735442059388371830518161 : Int) * 1565087686611913347569921368137354025000000 = (262590894129716012735442059388371830518161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082E2U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082E2AtanArgument_exact : q11EdgeS000G037082E2U / q11EdgeS000G037082Y = q11EdgeS000G037082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G037082E2U = N3.frac (505775303208678291881) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (505775303208678291881 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (505775303208678291881 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082E2U / q11EdgeS000G037082Y) = N3.frac (505775303208678291881) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082E2AtanArgument = N3.frac (505775303208678291881) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (505775303208678291881 : Int) * 82354336825000000000 = (505775303208678291881 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082E2U / q11EdgeS000G037082Y) = q11EdgeS000G037082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082E2LogK : Int := -2
def q11EdgeS000G037082E2LogDown : Rat := ((737905598295 : Rat) / 1099511627776)
def q11EdgeS000G037082E2LogUp : Rat := ((92238199787 : Rat) / 137438953472)
def q11EdgeS000G037082E2LogY : Rat := ((-361606029481 : Rat) / 1837417226071)
theorem q11EdgeS000G037082E2LogK_exact : logRed q11EdgeS000G037082E2LogArgument = q11EdgeS000G037082E2LogK := by
  have hBridge1 : q11EdgeS000G037082E2LogArgument = N3.frac (262590894129716012735442059388371830518161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (451499210052883718588842857442719718531441 : Int) * 262590894129716012735442059388371830518161 + (-75752676531053561902506818867981338576840 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082E2LogArgument.num = (262590894129716012735442059388371830518161 : Int) ∧ q11EdgeS000G037082E2LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (451499210052883718588842857442719718531441) (-75752676531053561902506818867981338576840) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 262590894129716012735442059388371830518161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (262590894129716012735442059388371830518161 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 262590894129716012735442059388371830518161 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195635960826489168446240171017169253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (262590894129716012735442059388371830518161 : Int) * 8 * (195635960826489168446240171017169253125000 : Int) = (262590894129716012735442059388371830518161 : Int) * 1565087686611913347569921368137354025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G037082E2LogArgument / pow2z (-3 : Int)) = N3.frac (262590894129716012735442059388371830518161) (195635960826489168446240171017169253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (195635960826489168446240171017169253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195635960826489168446240171017169253124999 rfl
  have hInt42 : (4 : Int) * 195635960826489168446240171017169253125000 < (262590894129716012735442059388371830518161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5228839083191364421365494096438479054482 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G037082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 262590894129716012735442059388371830518161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G037082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G037082E2LogDown_exact : rdn (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK) = q11EdgeS000G037082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G037082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G037082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G037082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G037082E2LogArgument = N3.frac (262590894129716012735442059388371830518161) (1565087686611913347569921368137354025000000) := rfl
  have hInt11 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (262590894129716012735442059388371830518161 : Int) * 4 * (391271921652978336892480342034338506250000 : Int) = (262590894129716012735442059388371830518161 : Int) * 1565087686611913347569921368137354025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK) = N3.frac (262590894129716012735442059388371830518161) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (391271921652978336892480342034338506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (737905598295 : Int) * 391271921652978336892480342034338506250000 ≤ (262590894129716012735442059388371830518161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343991002038467289667581450405147796289936 rfl
  have hInt19 : (262590894129716012735442059388371830518161 : Int) * 1099511627776 < ((737905598295 : Int)+1) * 391271921652978336892480342034338506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47280919614511047224898891629190709960063 rfl
  have hBridge20 : (rdn (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK)) = N3.frac (737905598295) 1099511627776 := root129_rdn_cert (737905598295 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G037082E2LogDown = N3.frac (737905598295) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (737905598295 : Int) * 1099511627776 = (737905598295 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK)) = q11EdgeS000G037082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G037082E2LogUp_exact : rup (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK) = q11EdgeS000G037082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G037082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G037082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G037082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G037082E2LogArgument = N3.frac (262590894129716012735442059388371830518161) (1565087686611913347569921368137354025000000) := rfl
  have hInt18 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (262590894129716012735442059388371830518161 : Int) * 4 * (391271921652978336892480342034338506250000 : Int) = (262590894129716012735442059388371830518161 : Int) * 1565087686611913347569921368137354025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK) = N3.frac (262590894129716012735442059388371830518161) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (391271921652978336892480342034338506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((737905598296 : Int)-1) * 391271921652978336892480342034338506250000 < (262590894129716012735442059388371830518161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343991002038467289667581450405147796289935 rfl
  have hInt26 : (262590894129716012735442059388371830518161 : Int) * 1099511627776 ≤ (737905598296 : Int) * 391271921652978336892480342034338506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47280919614511047224898891629190709960064 rfl
  have hBridge27 : (rup (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK)) = N3.frac (737905598296) 1099511627776 := root129_rup_cert (737905598296 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G037082E2LogUp = N3.frac (92238199787) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (737905598296 : Int) * 137438953472 = (92238199787 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G037082E2LogArgument / pow2z q11EdgeS000G037082E2LogK)) = q11EdgeS000G037082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G037082E2LogY_exact : logCoordinate q11EdgeS000G037082E2LogDown = q11EdgeS000G037082E2LogY := by
  have hBridge1 : q11EdgeS000G037082E2LogDown = N3.frac (737905598295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737905598295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-361606029481 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082E2LogDown - (1 : Rat)) = N3.frac (-361606029481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((737905598295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1837417226071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082E2LogDown + (1 : Rat)) = N3.frac (1837417226071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-361606029481 : Int) * 1099511627776 * (1837417226071 : Int) = (-361606029481 : Int) * 1099511627776 * (1837417226071 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082E2LogDown - (1 : Rat)) / (q11EdgeS000G037082E2LogDown + (1 : Rat))) = N3.frac (-361606029481) (1837417226071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082E2LogDown = ((q11EdgeS000G037082E2LogDown - (1 : Rat)) / (q11EdgeS000G037082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082E2LogDown = N3.frac (-361606029481) (1837417226071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt23 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-361606029481 : Int) * 1837417226071 = (-361606029481 : Int) * 1837417226071 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082E2LogDown = q11EdgeS000G037082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082E2LogH0 : Rat := ((219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804 : Rat) / 217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495)
def q11EdgeS000G037082E2LogH1 : Rat := ((21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469 : Rat) / 64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695)
def q11EdgeS000G037082E2LogH2 : Rat := ((3918290009737347009503186060020651249851043320859062477065364046828022440864 : Rat) / 19048110454454764514239922756118328108474624666370044081304324509907908760895)
def q11EdgeS000G037082E2LogH3 : Rat := ((166211098078027404572241079819873525262358076602617 : Rat) / 1128408448613850175547096476436780628944742274612419)
def q11EdgeS000G037082E2LogH4 : Rat := ((38313952974300056113231700 : Rat) / 334234104203582383887607059)
def q11EdgeS000G037082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082E2LogP1 : Rat := ((130758920557013841129361 : Rat) / 3376102062662448322097041)
def q11EdgeS000G037082E2LogP2 : Rat := ((17097895305235456892518068509925015987936268321 : Rat) / 11398065137513638136839358347846268979239820955681)
def q11EdgeS000G037082E2LogP3 : Rat := ((2235702333909423028169088806515781813252789112423373793902254567272881 : Rat) / 38481031221120736392403884355794602239342676093676856729907726282642239921)
def q11EdgeS000G037082E2LogP4 : Rat := ((292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041 : Rat) / 129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761)
def q11EdgeS000G037082E2LogP5 : Rat := ((38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801 : Rat) / 438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201)
def q11EdgeS000G037082E2LogP6 : Rat := ((4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161 : Rat) / 1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241)
theorem q11EdgeS000G037082E2LogH6_exact : hsum (q11EdgeS000G037082E2LogY ^ 2) 6 0 = q11EdgeS000G037082E2LogH6 := by
  have hBridge1 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt2 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge6 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge8 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082E2LogH5_exact : hsum (q11EdgeS000G037082E2LogY ^ 2) 5 1 = q11EdgeS000G037082E2LogH5 := by
  have hBridge1 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt2 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge6 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge8 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130758920557013841129361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3376102062662448322097041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH6)) = q11EdgeS000G037082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 5 0 q11EdgeS000G037082E2LogH6 q11EdgeS000G037082E2LogH5 q11EdgeS000G037082E2LogH6_exact hBridge32
theorem q11EdgeS000G037082E2LogH4_exact : hsum (q11EdgeS000G037082E2LogY ^ 2) 4 2 = q11EdgeS000G037082E2LogH4 := by
  have hBridge1 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt2 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge6 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge8 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E2LogH4 = N3.frac (38313952974300056113231700) (334234104203582383887607059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37137122689286931543067451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130758920557013841129361 : Int) * (1 : Int) * (37137122689286931543067451 : Int) = (130758920557013841129361 : Int) * 3376102062662448322097041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH5) = N3.frac (130758920557013841129361) (37137122689286931543067451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37137122689286931543067451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334234104203582383887607059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37137122689286931543067451 + (130758920557013841129361 : Int) * 9) * (334234104203582383887607059 : Int) = (38313952974300056113231700 : Int) * 9 * 37137122689286931543067451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH5)) = N3.frac (38313952974300056113231700) (334234104203582383887607059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334234104203582383887607059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334234104203582383887607059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38313952974300056113231700 : Int) * 334234104203582383887607059 = (38313952974300056113231700 : Int) * 334234104203582383887607059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH5)) = q11EdgeS000G037082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 4 1 q11EdgeS000G037082E2LogH5 q11EdgeS000G037082E2LogH4 q11EdgeS000G037082E2LogH5_exact hBridge32
theorem q11EdgeS000G037082E2LogH3_exact : hsum (q11EdgeS000G037082E2LogY ^ 2) 3 3 = q11EdgeS000G037082E2LogH3 := by
  have hBridge1 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt2 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge6 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge8 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E2LogH3 = N3.frac (166211098078027404572241079819873525262358076602617) (1128408448613850175547096476436780628944742274612419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E2LogH4 = N3.frac (38313952974300056113231700) (334234104203582383887607059) := rfl
  have hInt19 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334234104203582383887607059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1128408448613850175547096476436780628944742274612419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130758920557013841129361 : Int) * (38313952974300056113231700 : Int) * (1128408448613850175547096476436780628944742274612419 : Int) = (5009891133191665208370154614619149698823465943700 : Int) * 3376102062662448322097041 * 334234104203582383887607059 := rfl
  have hBridge23 : ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH4) = N3.frac (5009891133191665208370154614619149698823465943700) (1128408448613850175547096476436780628944742274612419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1128408448613850175547096476436780628944742274612419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1128408448613850175547096476436780628944742274612419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1128408448613850175547096476436780628944742274612419 + (5009891133191665208370154614619149698823465943700 : Int) * 7) * (1128408448613850175547096476436780628944742274612419 : Int) = (166211098078027404572241079819873525262358076602617 : Int) * 7 * 1128408448613850175547096476436780628944742274612419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH4)) = N3.frac (166211098078027404572241079819873525262358076602617) (1128408448613850175547096476436780628944742274612419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1128408448613850175547096476436780628944742274612419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1128408448613850175547096476436780628944742274612419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166211098078027404572241079819873525262358076602617 : Int) * 1128408448613850175547096476436780628944742274612419 = (166211098078027404572241079819873525262358076602617 : Int) * 1128408448613850175547096476436780628944742274612419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH4)) = q11EdgeS000G037082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 3 2 q11EdgeS000G037082E2LogH4 q11EdgeS000G037082E2LogH3 q11EdgeS000G037082E2LogH4_exact hBridge32
theorem q11EdgeS000G037082E2LogH2_exact : hsum (q11EdgeS000G037082E2LogY ^ 2) 2 4 = q11EdgeS000G037082E2LogH2 := by
  have hBridge1 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt2 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge6 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge8 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E2LogH2 = N3.frac (3918290009737347009503186060020651249851043320859062477065364046828022440864) (19048110454454764514239922756118328108474624666370044081304324509907908760895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E2LogH3 = N3.frac (166211098078027404572241079819873525262358076602617) (1128408448613850175547096476436780628944742274612419) := rfl
  have hInt19 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1128408448613850175547096476436780628944742274612419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3809622090890952902847984551223665621694924933274008816260864901981581752179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130758920557013841129361 : Int) * (166211098078027404572241079819873525262358076602617 : Int) * (3809622090890952902847984551223665621694924933274008816260864901981581752179 : Int) = (21733583769278821331040301759397125631223677517010732160899828969288137737 : Int) * 3376102062662448322097041 * 1128408448613850175547096476436780628944742274612419 := rfl
  have hBridge23 : ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH3) = N3.frac (21733583769278821331040301759397125631223677517010732160899828969288137737) (3809622090890952902847984551223665621694924933274008816260864901981581752179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3809622090890952902847984551223665621694924933274008816260864901981581752179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19048110454454764514239922756118328108474624666370044081304324509907908760895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3809622090890952902847984551223665621694924933274008816260864901981581752179 + (21733583769278821331040301759397125631223677517010732160899828969288137737 : Int) * 5) * (19048110454454764514239922756118328108474624666370044081304324509907908760895 : Int) = (3918290009737347009503186060020651249851043320859062477065364046828022440864 : Int) * 5 * 3809622090890952902847984551223665621694924933274008816260864901981581752179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH3)) = N3.frac (3918290009737347009503186060020651249851043320859062477065364046828022440864) (19048110454454764514239922756118328108474624666370044081304324509907908760895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19048110454454764514239922756118328108474624666370044081304324509907908760895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19048110454454764514239922756118328108474624666370044081304324509907908760895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3918290009737347009503186060020651249851043320859062477065364046828022440864 : Int) * 19048110454454764514239922756118328108474624666370044081304324509907908760895 = (3918290009737347009503186060020651249851043320859062477065364046828022440864 : Int) * 19048110454454764514239922756118328108474624666370044081304324509907908760895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH3)) = q11EdgeS000G037082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 2 3 q11EdgeS000G037082E2LogH3 q11EdgeS000G037082E2LogH2 q11EdgeS000G037082E2LogH3_exact hBridge32
theorem q11EdgeS000G037082E2LogH1_exact : hsum (q11EdgeS000G037082E2LogY ^ 2) 1 5 = q11EdgeS000G037082E2LogH1 := by
  have hBridge1 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt2 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge6 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge8 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E2LogH1 = N3.frac (21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469) (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E2LogH2 = N3.frac (3918290009737347009503186060020651249851043320859062477065364046828022440864) (19048110454454764514239922756118328108474624666370044081304324509907908760895) := rfl
  have hInt19 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19048110454454764514239922756118328108474624666370044081304324509907908760895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130758920557013841129361 : Int) * (3918290009737347009503186060020651249851043320859062477065364046828022440864 : Int) * (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) = (512351372102586747610467318630221650653273729420056266054674397208863656985773711561571809596607904 : Int) * 3376102062662448322097041 * 19048110454454764514239922756118328108474624666370044081304324509907908760895 := rfl
  have hBridge23 : ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH2) = N3.frac (512351372102586747610467318630221650653273729420056266054674397208863656985773711561571809596607904) (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 + (512351372102586747610467318630221650653273729420056266054674397208863656985773711561571809596607904 : Int) * 3) * (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) = (21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469 : Int) * 3 * 64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH2)) = N3.frac (21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469) (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469 : Int) * 64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 = (21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469 : Int) * 64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH2)) = q11EdgeS000G037082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 1 4 q11EdgeS000G037082E2LogH2 q11EdgeS000G037082E2LogH1 q11EdgeS000G037082E2LogH2_exact hBridge32
theorem q11EdgeS000G037082E2LogH0_exact : hsum (q11EdgeS000G037082E2LogY ^ 2) 0 6 = q11EdgeS000G037082E2LogH0 := by
  have hBridge1 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt2 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge6 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge8 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E2LogH0 = N3.frac (219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804) (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E2LogH1 = N3.frac (21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469) (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695) := rfl
  have hInt19 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130758920557013841129361 : Int) * (21948473037138212204917965799838867444466706410716354814625860134673039319782871696041560257015278469 : Int) * (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) = (2869958642210915791986459545275537970176904216387557047833375640091172881290165741010686383190966275970353212110042867028309 : Int) * 3376102062662448322097041 * 64308364995106876371922495443625937381440298043888895645713557212392526988391293953439965342256011695 := rfl
  have hBridge23 : ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH1) = N3.frac (2869958642210915791986459545275537970176904216387557047833375640091172881290165741010686383190966275970353212110042867028309) (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 + (2869958642210915791986459545275537970176904216387557047833375640091172881290165741010686383190966275970353212110042867028309 : Int) * 1) * (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) = (219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804 : Int) * 1 * 217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH1)) = N3.frac (219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804) (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804 : Int) * 217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 = (219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804 : Int) * 217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082E2LogY ^ 2) * q11EdgeS000G037082E2LogH1)) = q11EdgeS000G037082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 0 5 q11EdgeS000G037082E2LogH1 q11EdgeS000G037082E2LogH0 q11EdgeS000G037082E2LogH1_exact hBridge32
theorem q11EdgeS000G037082E2LogP0_exact : (q11EdgeS000G037082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082E2LogP0 := by
  have hBridge1 : q11EdgeS000G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082E2LogP1_exact : (q11EdgeS000G037082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082E2LogP1 := by
  have hBridge1 : q11EdgeS000G037082E2LogP1 = N3.frac (130758920557013841129361) (3376102062662448322097041) := rfl
  have hBridge2 : q11EdgeS000G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt4 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge8 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge10 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130758920557013841129361 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1 * 3376102062662448322097041 := rfl
  have hBridge15 : (q11EdgeS000G037082E2LogP0 * (q11EdgeS000G037082E2LogY ^ 2)) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130758920557013841129361 : Int) * 3376102062662448322097041 = (130758920557013841129361 : Int) * 3376102062662448322097041 := rfl
  have hBridge19 : (q11EdgeS000G037082E2LogP0 * (q11EdgeS000G037082E2LogY ^ 2)) = q11EdgeS000G037082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 0 q11EdgeS000G037082E2LogP0 q11EdgeS000G037082E2LogP1 q11EdgeS000G037082E2LogP0_exact hBridge19
theorem q11EdgeS000G037082E2LogP2_exact : (q11EdgeS000G037082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082E2LogP2 := by
  have hBridge1 : q11EdgeS000G037082E2LogP2 = N3.frac (17097895305235456892518068509925015987936268321) (11398065137513638136839358347846268979239820955681) := rfl
  have hBridge2 : q11EdgeS000G037082E2LogP1 = N3.frac (130758920557013841129361) (3376102062662448322097041) := rfl
  have hBridge3 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt4 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge8 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge10 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge9.trans hBridge8
  have hInt11 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11398065137513638136839358347846268979239820955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130758920557013841129361 : Int) * (130758920557013841129361 : Int) * (11398065137513638136839358347846268979239820955681 : Int) = (17097895305235456892518068509925015987936268321 : Int) * 3376102062662448322097041 * 3376102062662448322097041 := rfl
  have hBridge15 : (q11EdgeS000G037082E2LogP1 * (q11EdgeS000G037082E2LogY ^ 2)) = N3.frac (17097895305235456892518068509925015987936268321) (11398065137513638136839358347846268979239820955681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11398065137513638136839358347846268979239820955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11398065137513638136839358347846268979239820955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17097895305235456892518068509925015987936268321 : Int) * 11398065137513638136839358347846268979239820955681 = (17097895305235456892518068509925015987936268321 : Int) * 11398065137513638136839358347846268979239820955681 := rfl
  have hBridge19 : (q11EdgeS000G037082E2LogP1 * (q11EdgeS000G037082E2LogY ^ 2)) = q11EdgeS000G037082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 1 q11EdgeS000G037082E2LogP1 q11EdgeS000G037082E2LogP2 q11EdgeS000G037082E2LogP1_exact hBridge19
theorem q11EdgeS000G037082E2LogP3_exact : (q11EdgeS000G037082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082E2LogP3 := by
  have hBridge1 : q11EdgeS000G037082E2LogP3 = N3.frac (2235702333909423028169088806515781813252789112423373793902254567272881) (38481031221120736392403884355794602239342676093676856729907726282642239921) := rfl
  have hBridge2 : q11EdgeS000G037082E2LogP2 = N3.frac (17097895305235456892518068509925015987936268321) (11398065137513638136839358347846268979239820955681) := rfl
  have hBridge3 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt4 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge8 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge10 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge9.trans hBridge8
  have hInt11 : (11398065137513638136839358347846268979239820955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38481031221120736392403884355794602239342676093676856729907726282642239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17097895305235456892518068509925015987936268321 : Int) * (130758920557013841129361 : Int) * (38481031221120736392403884355794602239342676093676856729907726282642239921 : Int) = (2235702333909423028169088806515781813252789112423373793902254567272881 : Int) * 11398065137513638136839358347846268979239820955681 * 3376102062662448322097041 := rfl
  have hBridge15 : (q11EdgeS000G037082E2LogP2 * (q11EdgeS000G037082E2LogY ^ 2)) = N3.frac (2235702333909423028169088806515781813252789112423373793902254567272881) (38481031221120736392403884355794602239342676093676856729907726282642239921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38481031221120736392403884355794602239342676093676856729907726282642239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38481031221120736392403884355794602239342676093676856729907726282642239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2235702333909423028169088806515781813252789112423373793902254567272881 : Int) * 38481031221120736392403884355794602239342676093676856729907726282642239921 = (2235702333909423028169088806515781813252789112423373793902254567272881 : Int) * 38481031221120736392403884355794602239342676093676856729907726282642239921 := rfl
  have hBridge19 : (q11EdgeS000G037082E2LogP2 * (q11EdgeS000G037082E2LogY ^ 2)) = q11EdgeS000G037082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 2 q11EdgeS000G037082E2LogP2 q11EdgeS000G037082E2LogP3 q11EdgeS000G037082E2LogP2_exact hBridge19
theorem q11EdgeS000G037082E2LogP4_exact : (q11EdgeS000G037082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082E2LogP4 := by
  have hBridge1 : q11EdgeS000G037082E2LogP4 = N3.frac (292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041) (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761) := rfl
  have hBridge2 : q11EdgeS000G037082E2LogP3 = N3.frac (2235702333909423028169088806515781813252789112423373793902254567272881) (38481031221120736392403884355794602239342676093676856729907726282642239921) := rfl
  have hBridge3 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt4 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge8 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge10 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge9.trans hBridge8
  have hInt11 : (38481031221120736392403884355794602239342676093676856729907726282642239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2235702333909423028169088806515781813252789112423373793902254567272881 : Int) * (130758920557013841129361 : Int) * (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 : Int) = (292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041 : Int) * 38481031221120736392403884355794602239342676093676856729907726282642239921 * 3376102062662448322097041 := rfl
  have hBridge15 : (q11EdgeS000G037082E2LogP3 * (q11EdgeS000G037082E2LogY ^ 2)) = N3.frac (292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041) (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041 : Int) * 129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 = (292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041 : Int) * 129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 := rfl
  have hBridge19 : (q11EdgeS000G037082E2LogP3 * (q11EdgeS000G037082E2LogY ^ 2)) = q11EdgeS000G037082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 3 q11EdgeS000G037082E2LogP3 q11EdgeS000G037082E2LogP4 q11EdgeS000G037082E2LogP3_exact hBridge19
theorem q11EdgeS000G037082E2LogP5_exact : (q11EdgeS000G037082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082E2LogP5 := by
  have hBridge1 : q11EdgeS000G037082E2LogP5 = N3.frac (38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801) (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201) := rfl
  have hBridge2 : q11EdgeS000G037082E2LogP4 = N3.frac (292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041) (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761) := rfl
  have hBridge3 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt4 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge8 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge10 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge9.trans hBridge8
  have hInt11 : (129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292338023868792677619284586355264818791019343345807758665079700274106517277969894022908159041 : Int) * (130758920557013841129361 : Int) * (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 : Int) = (38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801 : Int) * 129915888879003790650348475643688762386748076856341203324673852954328337350285442330181748166173761 * 3376102062662448322097041 := rfl
  have hBridge15 : (q11EdgeS000G037082E2LogP4 * (q11EdgeS000G037082E2LogY ^ 2)) = N3.frac (38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801) (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801 : Int) * 438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 = (38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801 : Int) * 438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 := rfl
  have hBridge19 : (q11EdgeS000G037082E2LogP4 * (q11EdgeS000G037082E2LogY ^ 2)) = q11EdgeS000G037082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 4 q11EdgeS000G037082E2LogP4 q11EdgeS000G037082E2LogP5 q11EdgeS000G037082E2LogP4_exact hBridge19
theorem q11EdgeS000G037082E2LogP6_exact : (q11EdgeS000G037082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082E2LogP6 := by
  have hBridge1 : q11EdgeS000G037082E2LogP6 = N3.frac (4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161) (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241) := rfl
  have hBridge2 : q11EdgeS000G037082E2LogP5 = N3.frac (38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801) (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201) := rfl
  have hBridge3 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hInt4 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge8 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge10 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge9.trans hBridge8
  have hInt11 : (438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38225804438853877812728852183544496706459915697465082016637687497959986053710882274243494669047874838363708842702801 : Int) * (130758920557013841129361 : Int) * (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 : Int) = (4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161 : Int) * 438609300417030128722099499559884451234048180707525194060975335764699913352029523218796178496049671799266734158672709941201 * 3376102062662448322097041 := rfl
  have hBridge15 : (q11EdgeS000G037082E2LogP5 * (q11EdgeS000G037082E2LogY ^ 2)) = N3.frac (4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161) (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161 : Int) * 1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 = (4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161 : Int) * 1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 := rfl
  have hBridge19 : (q11EdgeS000G037082E2LogP5 * (q11EdgeS000G037082E2LogY ^ 2)) = q11EdgeS000G037082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2LogY ^ 2) 5 q11EdgeS000G037082E2LogP5 q11EdgeS000G037082E2LogP6 q11EdgeS000G037082E2LogP5_exact hBridge19
def q11EdgeS000G037082E2LogPositive : QI := ⟨((-1962738038539 : Rat) / 1099511627776), ((-1962738035497 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082E2LogPositive_exact : logPos q11EdgeS000G037082E2LogArgument q11EdgeS000G037082E2LogK = q11EdgeS000G037082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082E2LogArgument q11EdgeS000G037082E2LogK q11EdgeS000G037082E2LogDown q11EdgeS000G037082E2LogUp q11EdgeS000G037082E2LogY q11EdgeS000G037082E2LogH0 q11EdgeS000G037082E2LogP6 q11EdgeS000G037082E2LogPositive
    q11EdgeS000G037082E2LogDown_exact q11EdgeS000G037082E2LogUp_exact q11EdgeS000G037082E2LogY_exact q11EdgeS000G037082E2LogH0_exact q11EdgeS000G037082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E2LogDown = N3.frac (737905598295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082E2LogUp = N3.frac (92238199787) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G037082E2LogY = N3.frac (-361606029481) (1837417226071) := rfl
  have hBridge7 : q11EdgeS000G037082E2LogH0 = N3.frac (219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804) (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495) := rfl
  have hBridge8 : q11EdgeS000G037082E2LogP6 = N3.frac (4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161) (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (737905598295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737905598294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1837417226071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1837417226070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-361606029481 : Int) * 1 < (0 : Int) * 1837417226071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361606029480 rfl
  have hBridge16 : q11EdgeS000G037082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082E2LogY) = N3.frac (361606029481) (1837417226071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-361606029481) (1837417226071))
  have hInt18 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-361606029481 : Int) * (219981562348640829509425711827418341331030753666612528108016166843617629990544779734314794738735553816607386620653034287922804 : Int) * (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 : Int) = (-79546659319919055395865688718444847119468827490486738684431235180077811427052285371857287013629672366070992713750226080190717305476184724 : Int) * 1837417226071 * 217111603706429913717439252282142803360853849450224971060182791203526457109254613993304108355544587540637033408542991420894495 := rfl
  have hBridge22 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0) = N3.frac (-79546659319919055395865688718444847119468827490486738684431235180077811427052285371857287013629672366070992713750226080190717305476184724) (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-79546659319919055395865688718444847119468827490486738684431235180077811427052285371857287013629672366070992713750226080190717305476184724 : Int) * (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 : Int) = (-159093318639838110791731377436889694238937654980973477368862470360155622854104570743714574027259344732141985427500452160381434610952369448 : Int) * 1 * 398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) = N3.frac (-159093318639838110791731377436889694238937654980973477368862470360155622854104570743714574027259344732141985427500452160381434610952369448) (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2720828620270820462577601942138514370753052506021884951766792950106821774864638044928542778508740893014804805269089535723998100697590876543428524239943939589111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361606029481 : Int) * (4998364925848041261350163370587273295290029752084167655832546500537914672948936346934755774919735318907406425953193894180039746069518040161 : Int) * (2720828620270820462577601942138514370753052506021884951766792950106821774864638044928542778508740893014804805269089535723998100697590876543428524239943939589111 : Int) = (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441 : Int) * 1837417226071 * 1480789763840868872612224139550461826814814958264701220195265091888802153496591357215394252620579220083323459950610896290522056453695079560126086241 := rfl
  have hBridge32 : ((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) = N3.frac (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441) (2720828620270820462577601942138514370753052506021884951766792950106821774864638044928542778508740893014804805269089535723998100697590876543428524239943939589111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1837417226071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-361606029481 : Int) * (-361606029481 : Int) * (3376102062662448322097041 : Int) = (130758920557013841129361 : Int) * 1837417226071 * 1837417226071 := rfl
  have hBridge37 : (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) = N3.frac (130758920557013841129361) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082E2LogY ^ 2) = (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogY) := pow_two q11EdgeS000G037082E2LogY
  have hBridge39 : (q11EdgeS000G037082E2LogY ^ 2) = N3.frac (130758920557013841129361) (3376102062662448322097041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3376102062662448322097041 - (130758920557013841129361 : Int) * 1) * (3376102062662448322097041 : Int) = (3245343142105434480967680 : Int) * 1 * 3376102062662448322097041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2)) = N3.frac (3245343142105434480967680) (3376102062662448322097041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2720828620270820462577601942138514370753052506021884951766792950106821774864638044928542778508740893014804805269089535723998100697590876543428524239943939589111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3376102062662448322097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2615448922973792127545357761115716205870262702117954697885466160097758410947898357917049663369370544606034551455528339101083628729020908527706082642960349921280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3245343142105434480967680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441 : Int) * 3376102062662448322097041 * (2615448922973792127545357761115716205870262702117954697885466160097758410947898357917049663369370544606034551455528339101083628729020908527706082642960349921280 : Int) = (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441 : Int) * 2720828620270820462577601942138514370753052506021884951766792950106821774864638044928542778508740893014804805269089535723998100697590876543428524239943939589111 * (3245343142105434480967680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))) = N3.frac (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441) (2615448922973792127545357761115716205870262702117954697885466160097758410947898357917049663369370544606034551455528339101083628729020908527706082642960349921280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2615448922973792127545357761115716205870262702117954697885466160097758410947898357917049663369370544606034551455528339101083628729020908527706082642960349921280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441 : Int) * (1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 : Int) = (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441 : Int) * 1 * 2615448922973792127545357761115716205870262702117954697885466160097758410947898357917049663369370544606034551455528339101083628729020908527706082642960349921280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2)))) = N3.frac (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441) (1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G037082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G037082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G037082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G037082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((92238199787 : Int) * 1099511627776 - (737905598295 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082E2LogUp - q11EdgeS000G037082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (737905598295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (737905598295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (737905598295 : Int) = (1 : Int) * 1099511627776 * (737905598295 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082E2LogUp - q11EdgeS000G037082E2LogDown) / q11EdgeS000G037082E2LogDown) = N3.frac (1) (737905598295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-159093318639838110791731377436889694238937654980973477368862470360155622854104570743714574027259344732141985427500452160381434610952369448 : Int) * 1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 - (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441 : Int) * 398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145) * (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 : Int) = (-17210413746398593603669061085101444059058614725022841126571435500650756159154479379185705040292434306733444508174934739182096577576030708490367766690162160467241 : Int) * 398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 * 1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) = N3.frac (-17210413746398593603669061085101444059058614725022841126571435500650756159154479379185705040292434306733444508174934739182096577576030708490367766690162160467241) (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17210413746398593603669061085101444059058614725022841126571435500650756159154479379185705040292434306733444508174934739182096577576030708490367766690162160467241 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120) * (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 : Int) = (-7346708134909340845204397102886825668929134129223243017443003167236699335490702528369283924312677238949958819354568284808476011042815943895169798716583594571204441970542000857 : Int) * 43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) + ((q11EdgeS000G037082E2LogK : Rat) * L2.hi)) = N3.frac (-7346708134909340845204397102886825668929134129223243017443003167236699335490702528369283924312677238949958819354568284808476011042815943895169798716583594571204441970542000857) (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8630981445813514020899680611681863479371866916989250503022038328322602756128064581126263889118922797199914019803243519033575974805768998141430072721769154740224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-159093318639838110791731377436889694238937654980973477368862470360155622854104570743714574027259344732141985427500452160381434610952369448 : Int) * 1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 + (1807438894733003187277891601648747875500050516977514650548330471472816555584635549877281740729160810137548544772479474824976646738965894305919907986441 : Int) * 398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145) * (8630981445813514020899680611681863479371866916989250503022038328322602756128064581126263889118922797199914019803243519033575974805768998141430072721769154740224 : Int) = (-3442082725421525310258170144952119670048250988403901401211093712892189008389717342119951749678367883721766207819346156839690247825514404743723748499889646672427 : Int) * 398924600630094694289273102625707185999195696086874614712297316211393762414744970226034694942572749451475125913779617370328313832454379145 * 1307724461486896063772678880557858102935131351058977348942733080048879205473949178958524831684685272303017275727764169550541814364510454263853041321480174960640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) = N3.frac (-3442082725421525310258170144952119670048250988403901401211093712892189008389717342119951749678367883721766207819346156839690247825514404743723748499889646672427) (8630981445813514020899680611681863479371866916989250503022038328322602756128064581126263889118922797199914019803243519033575974805768998141430072721769154740224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8630981445813514020899680611681863479371866916989250503022038328322602756128064581126263889118922797199914019803243519033575974805768998141430072721769154740224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (737905598295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3442082725421525310258170144952119670048250988403901401211093712892189008389717342119951749678367883721766207819346156839690247825514404743723748499889646672427 : Int) * 737905598295 + (1 : Int) * 8630981445813514020899680611681863479371866916989250503022038328322602756128064581126263889118922797199914019803243519033575974805768998141430072721769154740224) * (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 : Int) = (-17210413627049143586357692573751129048843414247654024865144634844310180927272311277395714848306887943663476404617971953956073320924454673192556970319317777744599 : Int) * 8630981445813514020899680611681863479371866916989250503022038328322602756128064581126263889118922797199914019803243519033575974805768998141430072721769154740224 * 737905598295 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) + ((q11EdgeS000G037082E2LogUp - q11EdgeS000G037082E2LogDown) / q11EdgeS000G037082E2LogDown)) = N3.frac (-17210413627049143586357692573751129048843414247654024865144634844310180927272311277395714848306887943663476404617971953956073320924454673192556970319317777744599) (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17210413627049143586357692573751129048843414247654024865144634844310180927272311277395714848306887943663476404617971953956073320924454673192556970319317777744599 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120) * (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 : Int) = (-7346708123527290329324033798194705102520576496444537907253515774285643070907840772514370573296935222264355606764526932231455137319823192727095519301557685843171728964787750183 : Int) * 43154907229067570104498403058409317396859334584946252515110191641613013780640322905631319445594613985999570099016217595167879874028844990707150363608845773701120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) + ((q11EdgeS000G037082E2LogUp - q11EdgeS000G037082E2LogDown) / q11EdgeS000G037082E2LogDown)) + ((q11EdgeS000G037082E2LogK : Rat) * L2.lo)) = N3.frac (-7346708123527290329324033798194705102520576496444537907253515774285643070907840772514370573296935222264355606764526932231455137319823192727095519301557685843171728964787750183) (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1962738038539 : Int) * 4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 ≤ (-7346708134909340845204397102886825668929134129223243017443003167236699335490702528369283924312677238949958819354568284808476011042815943895169798716583594571204441970542000857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4024167207516543000144912618392527679824292926019287409869447255403341424161069617502201643991755175483124339221821609230603748463205312830332735007208040087631596743942995968 rfl
  have hInt115 : (-7346708134909340845204397102886825668929134129223243017443003167236699335490702528369283924312677238949958819354568284808476011042815943895169798716583594571204441970542000857 : Int) * 1099511627776 < ((-1962738038539 : Int)+1) * 4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91405457609072129754913723084801326071258239079499184055093420867430916674532466241019586095011447632374213006745284839819365743952298130355890672651671912368403256057004031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) + ((q11EdgeS000G037082E2LogK : Rat) * L2.hi))) = N3.frac (-1962738038539) 1099511627776 := root129_rdn_cert (-1962738038539 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1962738035497 : Int)-1) * 4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 < (-7346708123527290329324033798194705102520576496444537907253515774285643070907840772514370573296935222264355606764526932231455137319823192727095519301557685843171728964787750183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264582704799727791065150678955329824276509554541982511987672486049119755508410017119808716598994980583371551262850020971418599554786704269608021326677807221933409944828116991 rfl
  have hInt119 : (-7346708123527290329324033798194705102520576496444537907253515774285643070907840772514370573296935222264355606764526932231455137319823192727095519301557685843171728964787750183 : Int) * 1099511627776 ≤ (-1962738035497 : Int) * 4115572665125615129899826341477329005895551165098786593924540676270772340835602083743221230086766623115498552228566894070423114207157610960688625679859712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 850989960325887338834675662521999181619041610556804081936868190221652585327192066623412513487771642532127000965716873099004514652370906691080604353181904778066590055171883008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) + ((q11EdgeS000G037082E2LogUp - q11EdgeS000G037082E2LogDown) / q11EdgeS000G037082E2LogDown)) + ((q11EdgeS000G037082E2LogK : Rat) * L2.lo))) = N3.frac (-1962738035497) 1099511627776 := root129_rup_cert (-1962738035497 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082E2LogPositive.lo = N3.frac (-1962738038539) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082E2LogPositive.hi = N3.frac (-1962738035497) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1962738038539 : Int) * 1099511627776 = (-1962738038539 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) + ((q11EdgeS000G037082E2LogK : Rat) * L2.hi))) = q11EdgeS000G037082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1962738035497 : Int) * 1099511627776 = (-1962738035497 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082E2LogY * q11EdgeS000G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E2LogY) * q11EdgeS000G037082E2LogP6) / ((1 : Rat) - (q11EdgeS000G037082E2LogY ^ 2))))) + ((q11EdgeS000G037082E2LogUp - q11EdgeS000G037082E2LogDown) / q11EdgeS000G037082E2LogDown)) + ((q11EdgeS000G037082E2LogK : Rat) * L2.lo))) = q11EdgeS000G037082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082E2LogValue : QI := ⟨((-1962738038539 : Rat) / 1099511627776), ((-1962738035497 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082E2LogValue_exact : logI q11EdgeS000G037082E2LogArgument = q11EdgeS000G037082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082E2LogArgument q11EdgeS000G037082E2LogK q11EdgeS000G037082E2LogPositive q11EdgeS000G037082E2LogValue q11EdgeS000G037082E2LogK_exact q11EdgeS000G037082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E2LogArgument = N3.frac (262590894129716012735442059388371830518161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (262590894129716012735442059388371830518161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262590894129716012735442059388371830518160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082E2LogPositive.lo = N3.frac (-1962738038539) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082E2LogPositive.hi = N3.frac (-1962738035497) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082E2LogValue.lo = N3.frac (-1962738038539) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082E2LogValue.hi = N3.frac (-1962738035497) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1962738038539 : Int) * 1099511627776 = (-1962738038539 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082E2LogPositive.lo = q11EdgeS000G037082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1962738035497 : Int) * 1099511627776 = (-1962738035497 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082E2LogPositive.hi = q11EdgeS000G037082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082E2AtanMagnitude : Rat := ((505775303208678291881 : Rat) / 82354336825000000000)
def q11EdgeS000G037082E2AtanReduced : Rat := ((82354336825000000000 : Rat) / 505775303208678291881)
def q11EdgeS000G037082E2AtanRatio : Rat := ((-176357955908678291881 : Rat) / 2105455549659713167524)
def q11EdgeS000G037082E2AtanDown : Rat := ((-46048852279 : Rat) / 549755813888)
def q11EdgeS000G037082E2AtanUp : Rat := ((-92097704557 : Rat) / 1099511627776)
def q11EdgeS000G037082E2AtanIndex : Nat := 1
theorem q11EdgeS000G037082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082E2AtanArgument = q11EdgeS000G037082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082E2AtanArgument = N3.frac (505775303208678291881) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (505775303208678291881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505775303208678291881 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082E2AtanMagnitude = N3.frac (505775303208678291881) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (505775303208678291881 : Int) * 82354336825000000000 = (505775303208678291881 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082E2AtanArgument = q11EdgeS000G037082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082E2AtanMagnitude = q11EdgeS000G037082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G037082E2AtanMagnitude = N3.frac (505775303208678291881) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (505775303208678291881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423420966383678291880 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (505775303208678291881 : Int) = (82354336825000000000 : Int) * 1 * (505775303208678291881 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082E2AtanMagnitude) = N3.frac (82354336825000000000) (505775303208678291881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082E2AtanReduced = N3.frac (82354336825000000000) (505775303208678291881) := rfl
  have hInt14 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 505775303208678291881 = (82354336825000000000 : Int) * 505775303208678291881 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082E2AtanMagnitude) = q11EdgeS000G037082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082E2AtanIndex_exact : atIdx q11EdgeS000G037082E2AtanReduced = q11EdgeS000G037082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G037082E2AtanReduced = N3.frac (82354336825000000000) (505775303208678291881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (505775303208678291881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505775303208678291880 rfl
  have hInt12 : (1 : Int) * 505775303208678291881 ≤ (82354336825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153059391391321708119 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G037082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (505775303208678291881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505775303208678291880 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (82354336825000000000 : Int) * 8 < (3 : Int) * 505775303208678291881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 858491215026034875642 rfl
  have hBridge25 : q11EdgeS000G037082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G037082E2AtanIndex]
theorem q11EdgeS000G037082E2AtanRatio_exact : (q11EdgeS000G037082E2AtanReduced - (q11EdgeS000G037082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082E2AtanReduced * ((q11EdgeS000G037082E2AtanIndex : Rat) / 4)) = q11EdgeS000G037082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G037082E2AtanReduced = N3.frac (82354336825000000000) (505775303208678291881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G037082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G037082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G037082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2023101212834713167524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 4 - (1 : Int) * 505775303208678291881) * (2023101212834713167524 : Int) = (-176357955908678291881 : Int) * 505775303208678291881 * 4 := rfl
  have hBridge16 : (q11EdgeS000G037082E2AtanReduced - ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-176357955908678291881) (2023101212834713167524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (1 : Int) * (505775303208678291881 : Int) = (20588584206250000000 : Int) * 505775303208678291881 * 4 := rfl
  have hBridge22 : (q11EdgeS000G037082E2AtanReduced * ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (20588584206250000000) (505775303208678291881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 505775303208678291881 + (20588584206250000000 : Int) * 1) * (505775303208678291881 : Int) = (526363887414928291881 : Int) * 1 * 505775303208678291881 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082E2AtanReduced * ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (526363887414928291881) (505775303208678291881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2023101212834713167524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (505775303208678291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2105455549659713167524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (526363887414928291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-176357955908678291881 : Int) * 505775303208678291881 * (2105455549659713167524 : Int) = (-176357955908678291881 : Int) * 2023101212834713167524 * (526363887414928291881 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082E2AtanReduced - ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082E2AtanReduced * ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-176357955908678291881) (2105455549659713167524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082E2AtanRatio = N3.frac (-176357955908678291881) (2105455549659713167524) := rfl
  have hInt35 : (2105455549659713167524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2105455549659713167524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-176357955908678291881 : Int) * 2105455549659713167524 = (-176357955908678291881 : Int) * 2105455549659713167524 := rfl
  have hBridge38 : ((q11EdgeS000G037082E2AtanReduced - ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082E2AtanReduced * ((q11EdgeS000G037082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082E2AtanDown_exact : rdn q11EdgeS000G037082E2AtanRatio = q11EdgeS000G037082E2AtanDown := by
  have hBridge1 : q11EdgeS000G037082E2AtanRatio = N3.frac (-176357955908678291881) (2105455549659713167524) := rfl
  have hInt2 : 0 < (2105455549659713167524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92097704558 : Int) * 2105455549659713167524 ≤ (-176357955908678291881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162854826854157487736 rfl
  have hInt4 : (-176357955908678291881 : Int) * 1099511627776 < ((-92097704558 : Int)+1) * 2105455549659713167524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1942600722805555679787 rfl
  have hBridge5 : (rdn q11EdgeS000G037082E2AtanRatio) = N3.frac (-92097704558) 1099511627776 := root129_rdn_cert (-92097704558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92097704558 : Int) * 549755813888 = (-46048852279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082E2AtanRatio) = q11EdgeS000G037082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082E2AtanUp_exact : rup q11EdgeS000G037082E2AtanRatio = q11EdgeS000G037082E2AtanUp := by
  have hBridge1 : q11EdgeS000G037082E2AtanRatio = N3.frac (-176357955908678291881) (2105455549659713167524) := rfl
  have hInt2 : 0 < (2105455549659713167524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92097704557 : Int)-1) * 2105455549659713167524 < (-176357955908678291881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162854826854157487735 rfl
  have hInt4 : (-176357955908678291881 : Int) * 1099511627776 ≤ (-92097704557 : Int) * 2105455549659713167524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1942600722805555679788 rfl
  have hBridge5 : (rup q11EdgeS000G037082E2AtanRatio) = N3.frac (-92097704557) 1099511627776 := root129_rup_cert (-92097704557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082E2AtanUp = N3.frac (-92097704557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92097704557 : Int) * 1099511627776 = (-92097704557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082E2AtanRatio) = q11EdgeS000G037082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082E2AtanH0 : Rat := ((8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G037082E2AtanH1 : Rat := ((9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G037082E2AtanH2 : Rat := ((19036282377964629909951534665419309626386421700517809347448214106442652917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G037082E2AtanH3 : Rat := ((8993976836853185340749303507703550388680270662559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G037082E2AtanH4 : Rat := ((3305461532774311758997415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G037082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082E2AtanP1 : Rat := ((2120496796213163493841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G037082E2AtanP2 : Rat := ((4496506662750290627473451141978502044933281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G037082E2AtanP3 : Rat := ((9534827972513134893937469761918351715054619231477217349699422321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G037082E2AtanP4 : Rat := ((20218572168157755854304002601750189649208231347504338850560830568585854669123741424961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G037082E2AtanP5 : Rat := ((42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G037082E2AtanP6 : Rat := ((90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G037082E2AtanH6_exact : hsum (-q11EdgeS000G037082E2AtanDown ^ 2) 6 0 = q11EdgeS000G037082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge8 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (-2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082E2AtanH5_exact : hsum (-q11EdgeS000G037082E2AtanDown ^ 2) 5 1 = q11EdgeS000G037082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge8 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (-2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2120496796213163493841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH6)) = q11EdgeS000G037082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E2AtanDown ^ 2) 5 0 q11EdgeS000G037082E2AtanH6 q11EdgeS000G037082E2AtanH5 q11EdgeS000G037082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5672e4f8c7a21b62 : q11EdgeS000G037082E2AtanH4 = N3.frac (3305461532774311758997415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanH4_exact : hsum (-q11EdgeS000G037082E2AtanDown ^ 2) 4 2 = q11EdgeS000G037082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge8 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (-2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E2AtanH4 = N3.frac (3305461532774311758997415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5672e4f8c7a21b62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2120496796213163493841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2120496796213163493841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH5) = N3.frac (-2120496796213163493841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2120496796213163493841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305461532774311758997415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH5)) = N3.frac (3305461532774311758997415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305461532774311758997415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305461532774311758997415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH5)) = q11EdgeS000G037082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E2AtanDown ^ 2) 4 1 q11EdgeS000G037082E2AtanH5 q11EdgeS000G037082E2AtanH4 q11EdgeS000G037082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3d91542fd4f72ec6 : q11EdgeS000G037082E2AtanH3 = N3.frac (8993976836853185340749303507703550388680270662559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanH3_exact : hsum (-q11EdgeS000G037082E2AtanDown ^ 2) 3 3 = q11EdgeS000G037082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge8 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (-2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E2AtanH3 = N3.frac (8993976836853185340749303507703550388680270662559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d91542fd4f72ec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E2AtanH4 = N3.frac (3305461532774311758997415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5672e4f8c7a21b62
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2120496796213163493841 : Int) * (3305461532774311758997415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7009220590253780805142342104064399348687421015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH4) = N3.frac (-7009220590253780805142342104064399348687421015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7009220590253780805142342104064399348687421015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8993976836853185340749303507703550388680270662559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH4)) = N3.frac (8993976836853185340749303507703550388680270662559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8993976836853185340749303507703550388680270662559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8993976836853185340749303507703550388680270662559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH4)) = q11EdgeS000G037082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E2AtanDown ^ 2) 3 2 q11EdgeS000G037082E2AtanH4 q11EdgeS000G037082E2AtanH3 q11EdgeS000G037082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd81c0e802c7f504 : q11EdgeS000G037082E2AtanH2 = N3.frac (19036282377964629909951534665419309626386421700517809347448214106442652917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanH2_exact : hsum (-q11EdgeS000G037082E2AtanDown ^ 2) 2 4 = q11EdgeS000G037082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge8 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (-2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E2AtanH2 = N3.frac (19036282377964629909951534665419309626386421700517809347448214106442652917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd81c0e802c7f504
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E2AtanH3 = N3.frac (8993976836853185340749303507703550388680270662559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d91542fd4f72ec6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2120496796213163493841 : Int) * (8993976836853185340749303507703550388680270662559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19071699067762581763521716962520985561610474067700436692460608385799119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH3) = N3.frac (-19071699067762581763521716962520985561610474067700436692460608385799119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19071699067762581763521716962520985561610474067700436692460608385799119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19036282377964629909951534665419309626386421700517809347448214106442652917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH3)) = N3.frac (19036282377964629909951534665419309626386421700517809347448214106442652917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19036282377964629909951534665419309626386421700517809347448214106442652917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19036282377964629909951534665419309626386421700517809347448214106442652917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH3)) = q11EdgeS000G037082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E2AtanDown ^ 2) 2 3 q11EdgeS000G037082E2AtanH3 q11EdgeS000G037082E2AtanH2 q11EdgeS000G037082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9042d63e2ae84a36 : q11EdgeS000G037082E2AtanH1 = N3.frac (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanH1_exact : hsum (-q11EdgeS000G037082E2AtanDown ^ 2) 1 5 = q11EdgeS000G037082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge8 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (-2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E2AtanH1 = N3.frac (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9042d63e2ae84a36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E2AtanH2 = N3.frac (19036282377964629909951534665419309626386421700517809347448214106442652917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd81c0e802c7f504
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2120496796213163493841 : Int) * (19036282377964629909951534665419309626386421700517809347448214106442652917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-40366375794283099186808797995230376403544971277079580275447145587979238084983691695492630184197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH2) = N3.frac (-40366375794283099186808797995230376403544971277079580275447145587979238084983691695492630184197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-40366375794283099186808797995230376403544971277079580275447145587979238084983691695492630184197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH2)) = N3.frac (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH2)) = q11EdgeS000G037082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E2AtanDown ^ 2) 1 4 q11EdgeS000G037082E2AtanH2 q11EdgeS000G037082E2AtanH1 q11EdgeS000G037082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b63beedb63b1301b : q11EdgeS000G037082E2AtanH0 = N3.frac (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanH0_exact : hsum (-q11EdgeS000G037082E2AtanDown ^ 2) 0 6 = q11EdgeS000G037082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge8 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (-2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E2AtanH0 = N3.frac (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b63beedb63b1301b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E2AtanH1 = N3.frac (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9042d63e2ae84a36
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2120496796213163493841 : Int) * (9596606383927010436618855540386928578151625822949224909134056983453676165339390664853418347986683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20349573091636017674523570817177076784099095936480425668776532628268866663459514895593115116215548889356523696420519403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH1) = N3.frac (-20349573091636017674523570817177076784099095936480425668776532628268866663459514895593115116215548889356523696420519403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20349573091636017674523570817177076784099095936480425668776532628268866663459514895593115116215548889356523696420519403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH1)) = N3.frac (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082E2AtanDown ^ 2)) * q11EdgeS000G037082E2AtanH1)) = q11EdgeS000G037082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E2AtanDown ^ 2) 0 5 q11EdgeS000G037082E2AtanH1 q11EdgeS000G037082E2AtanH0 q11EdgeS000G037082E2AtanH1_exact hBridge33
theorem q11EdgeS000G037082E2AtanP0_exact : (q11EdgeS000G037082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_103e205d80c84893 : q11EdgeS000G037082E2AtanP1 = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanP1_exact : (q11EdgeS000G037082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G037082E2AtanP1 = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_103e205d80c84893
  have hBridge2 : q11EdgeS000G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge10 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2120496796213163493841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E2AtanP0 * (q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2120496796213163493841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2120496796213163493841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E2AtanP0 * (q11EdgeS000G037082E2AtanDown ^ 2)) = q11EdgeS000G037082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2AtanDown ^ 2) 0 q11EdgeS000G037082E2AtanP0 q11EdgeS000G037082E2AtanP1 q11EdgeS000G037082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b93ef985d1cab50b : q11EdgeS000G037082E2AtanP2 = N3.frac (4496506662750290627473451141978502044933281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanP2_exact : (q11EdgeS000G037082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G037082E2AtanP2 = N3.frac (4496506662750290627473451141978502044933281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b93ef985d1cab50b
  have hBridge2 : q11EdgeS000G037082E2AtanP1 = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_103e205d80c84893
  have hBridge3 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge10 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2120496796213163493841 : Int) * (2120496796213163493841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4496506662750290627473451141978502044933281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E2AtanP1 * (q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (4496506662750290627473451141978502044933281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4496506662750290627473451141978502044933281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4496506662750290627473451141978502044933281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E2AtanP1 * (q11EdgeS000G037082E2AtanDown ^ 2)) = q11EdgeS000G037082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2AtanDown ^ 2) 1 q11EdgeS000G037082E2AtanP1 q11EdgeS000G037082E2AtanP2 q11EdgeS000G037082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8082476c18cb49d7 : q11EdgeS000G037082E2AtanP3 = N3.frac (9534827972513134893937469761918351715054619231477217349699422321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanP3_exact : (q11EdgeS000G037082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G037082E2AtanP3 = N3.frac (9534827972513134893937469761918351715054619231477217349699422321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8082476c18cb49d7
  have hBridge2 : q11EdgeS000G037082E2AtanP2 = N3.frac (4496506662750290627473451141978502044933281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b93ef985d1cab50b
  have hBridge3 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge10 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4496506662750290627473451141978502044933281 : Int) * (2120496796213163493841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9534827972513134893937469761918351715054619231477217349699422321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E2AtanP2 * (q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (9534827972513134893937469761918351715054619231477217349699422321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9534827972513134893937469761918351715054619231477217349699422321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9534827972513134893937469761918351715054619231477217349699422321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E2AtanP2 * (q11EdgeS000G037082E2AtanDown ^ 2)) = q11EdgeS000G037082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2AtanDown ^ 2) 2 q11EdgeS000G037082E2AtanP2 q11EdgeS000G037082E2AtanP3 q11EdgeS000G037082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a8ae7713d4a088a7 : q11EdgeS000G037082E2AtanP4 = N3.frac (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanP4_exact : (q11EdgeS000G037082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G037082E2AtanP4 = N3.frac (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8ae7713d4a088a7
  have hBridge2 : q11EdgeS000G037082E2AtanP3 = N3.frac (9534827972513134893937469761918351715054619231477217349699422321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8082476c18cb49d7
  have hBridge3 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge10 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9534827972513134893937469761918351715054619231477217349699422321 : Int) * (2120496796213163493841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E2AtanP3 * (q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E2AtanP3 * (q11EdgeS000G037082E2AtanDown ^ 2)) = q11EdgeS000G037082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2AtanDown ^ 2) 3 q11EdgeS000G037082E2AtanP3 q11EdgeS000G037082E2AtanP4 q11EdgeS000G037082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8c46ebbecc3dcca3 : q11EdgeS000G037082E2AtanP5 = N3.frac (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanP5_exact : (q11EdgeS000G037082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G037082E2AtanP5 = N3.frac (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c46ebbecc3dcca3
  have hBridge2 : q11EdgeS000G037082E2AtanP4 = N3.frac (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8ae7713d4a088a7
  have hBridge3 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge10 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20218572168157755854304002601750189649208231347504338850560830568585854669123741424961 : Int) * (2120496796213163493841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E2AtanP4 * (q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E2AtanP4 * (q11EdgeS000G037082E2AtanDown ^ 2)) = q11EdgeS000G037082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2AtanDown ^ 2) 4 q11EdgeS000G037082E2AtanP4 q11EdgeS000G037082E2AtanP5 q11EdgeS000G037082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_734cad6dba204752 : q11EdgeS000G037082E2AtanP6 = N3.frac (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanP6_exact : (q11EdgeS000G037082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G037082E2AtanP6 = N3.frac (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_734cad6dba204752
  have hBridge2 : q11EdgeS000G037082E2AtanP5 = N3.frac (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c46ebbecc3dcca3
  have hBridge3 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46048852279 : Int) * (-46048852279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2120496796213163493841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E2AtanDown ^ 2) = (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanDown) := pow_two q11EdgeS000G037082E2AtanDown
  have hBridge10 : (q11EdgeS000G037082E2AtanDown ^ 2) = N3.frac (2120496796213163493841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42873417506583155995442790133352254095478243036319293902082808289077463703101129179003754673062550687165201 : Int) * (2120496796213163493841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E2AtanP5 * (q11EdgeS000G037082E2AtanDown ^ 2)) = N3.frac (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E2AtanP5 * (q11EdgeS000G037082E2AtanDown ^ 2)) = q11EdgeS000G037082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E2AtanDown ^ 2) 5 q11EdgeS000G037082E2AtanP5 q11EdgeS000G037082E2AtanP6 q11EdgeS000G037082E2AtanP5_exact hBridge19
def q11EdgeS000G037082E2AtanSeries : QI := ⟨((-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751 : Rat) / (45045 * 2 ^ 507)), ((-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G037082E2AtanShifted : QI := ⟨((290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS000G037082E2AtanPositive : QI := ⟨((2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS000G037082E2AtanValue : QI := ⟨((1549635154287 : Rat) / 1099511627776), ((1549635154289 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_35ffe8c6a1d59c6d : q11EdgeS000G037082E2AtanSeries.lo = N3.frac (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24ab12e49b59ea52 : q11EdgeS000G037082E2AtanSeries.hi = N3.frac (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanSeries_exact : atser q11EdgeS000G037082E2AtanRatio = q11EdgeS000G037082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082E2AtanRatio q11EdgeS000G037082E2AtanDown q11EdgeS000G037082E2AtanUp q11EdgeS000G037082E2AtanH0 q11EdgeS000G037082E2AtanP6 q11EdgeS000G037082E2AtanSeries
    q11EdgeS000G037082E2AtanDown_exact q11EdgeS000G037082E2AtanUp_exact q11EdgeS000G037082E2AtanH0_exact q11EdgeS000G037082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E2AtanDown = N3.frac (-46048852279) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G037082E2AtanUp = N3.frac (-92097704557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082E2AtanH0 = N3.frac (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b63beedb63b1301b
  have hBridge7 : q11EdgeS000G037082E2AtanP6 = N3.frac (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_734cad6dba204752
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-46048852279 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46048852278 rfl
  have hBridge11 : q11EdgeS000G037082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-46048852279 : Int) * (8717439321020803692440476361790670720630383884681937027415437012697262393383761910291634569567063343615921299434018996757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-401428075544833048719049244984489955934639025264780689075033832161925283300630839164326330103443448894005377630126867088942873059203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanH0) = N3.frac (-401428075544833048719049244984489955934639025264780689075033832161925283300630839164326330103443448894005377630126867088942873059203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G037082E2AtanDown) = N3.frac (46048852279) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46048852279) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (46048852279 : Int) * (90912944465418938664511787229062778967498181230789317837770881648677101140032987369707470858547878485488651035207285641113027041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4186436749937007330411064829765390644291551889697787703682691015687523806167321528574732085007968560827109136651240724632171591353541476439 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G037082E2AtanDown) * q11EdgeS000G037082E2AtanP6) = N3.frac (4186436749937007330411064829765390644291551889697787703682691015687523806167321528574732085007968560827109136651240724632171591353541476439) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4186436749937007330411064829765390644291551889697787703682691015687523806167321528574732085007968560827109136651240724632171591353541476439 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4186436749937007330411064829765390644291551889697787703682691015687523806167321528574732085007968560827109136651240724632171591353541476439 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G037082E2AtanDown) * q11EdgeS000G037082E2AtanP6) / (13 : Rat)) = N3.frac (4186436749937007330411064829765390644291551889697787703682691015687523806167321528574732085007968560827109136651240724632171591353541476439) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-401428075544833048719049244984489955934639025264780689075033832161925283300630839164326330103443448894005377630126867088942873059203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4186436749937007330411064829765390644291551889697787703682691015687523806167321528574732085007968560827109136651240724632171591353541476439 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanH0) - (((-q11EdgeS000G037082E2AtanDown) * q11EdgeS000G037082E2AtanP6) / (13 : Rat))) = N3.frac (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-401428075544833048719049244984489955934639025264780689075033832161925283300630839164326330103443448894005377630126867088942873059203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4186436749937007330411064829765390644291551889697787703682691015687523806167321528574732085007968560827109136651240724632171591353541476439 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1577214487044157351101757804279396963253609471880179234486276025361407014160419717606608748339964933170852056368959104396648141596252664436411084748561786481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanH0) + (((-q11EdgeS000G037082E2AtanDown) * q11EdgeS000G037082E2AtanP6) / (13 : Rat))) = N3.frac (-1577214487044157351101757804279396963253609471880179234486276025361407014160419717606608748339964933170852056368959104396648141596252664436411084748561786481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-92097704557 : Int) * 549755813888 - (-46048852279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS000G037082E2AtanUp - q11EdgeS000G037082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1577214487044157351101757804279396963253609471880179234486276025361407014160419717606608748339964933170852056368959104396648141596252664436411084748561786481 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanH0) + (((-q11EdgeS000G037082E2AtanDown) * q11EdgeS000G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G037082E2AtanUp - q11EdgeS000G037082E2AtanDown)) = N3.frac (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G037082E2AtanSeries.lo = N3.frac (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35ffe8c6a1d59c6d
  have hBridge53 : q11EdgeS000G037082E2AtanSeries.hi = N3.frac (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24ab12e49b59ea52
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanH0) - (((-q11EdgeS000G037082E2AtanDown) * q11EdgeS000G037082E2AtanP6) / (13 : Rat))) = q11EdgeS000G037082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G037082E2AtanDown * q11EdgeS000G037082E2AtanH0) + (((-q11EdgeS000G037082E2AtanDown) * q11EdgeS000G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G037082E2AtanUp - q11EdgeS000G037082E2AtanDown)) = q11EdgeS000G037082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a2d2ba31e0586f54 : q11EdgeS000G037082E2AtanShifted.lo = N3.frac (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e23c9f6557625099 : q11EdgeS000G037082E2AtanShifted.hi = N3.frac (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanShifted_exact : atanS q11EdgeS000G037082E2AtanReduced = q11EdgeS000G037082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082E2AtanReduced q11EdgeS000G037082E2AtanRatio q11EdgeS000G037082E2AtanIndex q11EdgeS000G037082E2AtanSeries q11EdgeS000G037082E2AtanShifted
    q11EdgeS000G037082E2AtanIndex_exact q11EdgeS000G037082E2AtanRatio_exact q11EdgeS000G037082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G037082E2AtanSeries.lo = N3.frac (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35ffe8c6a1d59c6d
  have hBridge9 : q11EdgeS000G037082E2AtanSeries.hi = N3.frac (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24ab12e49b59ea52
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1577214487044186363108434867740196711932879746037344174940871631030193535209158432146585487878157956064201161591085636262965134694474365385539164790993508751 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G037082E2AtanSeries.lo) = N3.frac (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1577214487026991925876051765453397934052433547045896323922757516390404728363749201252221987798177922866592413321974924207150612137228561157056404473705604721 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G037082E2AtanSeries.hi) = N3.frac (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G037082E2AtanShifted.lo = N3.frac (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2d2ba31e0586f54
  have hBridge21 : q11EdgeS000G037082E2AtanShifted.hi = N3.frac (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23c9f6557625099
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G037082E2AtanSeries.lo) = q11EdgeS000G037082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G037082E2AtanSeries.hi) = q11EdgeS000G037082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G037082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_33260fd1b4f166ad : q11EdgeS000G037082E2AtanPositive.lo = N3.frac (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4fa5bef999e6520 : q11EdgeS000G037082E2AtanPositive.hi = N3.frac (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E2AtanPositive_exact : atanP q11EdgeS000G037082E2AtanMagnitude = q11EdgeS000G037082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082E2AtanMagnitude q11EdgeS000G037082E2AtanReduced q11EdgeS000G037082E2AtanShifted q11EdgeS000G037082E2AtanPositive
    q11EdgeS000G037082E2AtanReduced_exact q11EdgeS000G037082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E2AtanMagnitude = N3.frac (505775303208678291881) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (505775303208678291881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423420966383678291880 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082E2AtanShifted.lo = N3.frac (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2d2ba31e0586f54
  have hBridge24 : q11EdgeS000G037082E2AtanShifted.hi = N3.frac (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23c9f6557625099
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (290528397024250797499578843229704750077006268039580058851744601287452343444830871401110801938145635305234042672070854556085983379755481548977636122102254417326593990536799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082E2AtanShifted.hi) = N3.frac (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (290528397022611008178620679820513113440525870219659590788973436705526443049758735955383317342284537404773201015942093039316277094946707960937573284931471149570864412283297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082E2AtanShifted.lo) = N3.frac (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082E2AtanPositive.lo = N3.frac (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33260fd1b4f166ad
  have hBridge46 : q11EdgeS000G037082E2AtanPositive.hi = N3.frac (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4fa5bef999e6520
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082E2AtanShifted.hi) = q11EdgeS000G037082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082E2AtanShifted.lo) = q11EdgeS000G037082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082E2AtanValue_exact : atanI q11EdgeS000G037082E2AtanArgument = q11EdgeS000G037082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082E2AtanArgument q11EdgeS000G037082E2AtanMagnitude q11EdgeS000G037082E2AtanPositive q11EdgeS000G037082E2AtanValue
    q11EdgeS000G037082E2AtanMagnitude_exact q11EdgeS000G037082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E2AtanArgument = N3.frac (505775303208678291881) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (505775303208678291881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505775303208678291881 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082E2AtanPositive.lo = N3.frac (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33260fd1b4f166ad
  have hBridge10 : q11EdgeS000G037082E2AtanPositive.hi = N3.frac (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4fa5bef999e6520
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1549635154287 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 994967902391949528339946122593355806144697029809526348641662488780620776746945032075352906017911759222374844064103656297816590046493618535607891880490151962030907857043456 rfl
  have hInt13 : (2536787640385477831647512053726520647497387386004844569796666327261451117759356342052088166286938269905541937063995197007662700148043846503647336043256015131438655000203681 : Int) * 1099511627776 < ((1549635154287 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 804957389755044008461129681771868849758606692895672057636106794372337558934800150111132705662024187541073528574152488704749221978767703853151672636885848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS000G037082E2AtanPositive.lo) = N3.frac (1549635154287) 1099511627776 := root129_rdn_cert (1549635154287 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1549635154289 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 998010045636561892793234344293722028566072304762527276271004607345422982545783108662785899039714210771095747106687984922899054702426950128132635659317542237953751030693887 rfl
  have hInt17 : (2536787640387117620977469843596447251817873162846591161138954010456903010185817323913580442561208093716935206778523638258249648296043900816700227940553105011138182401044063 : Int) * 1099511627776 ≤ (1549635154289 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 801915246510431644007841460071502627337231417942671130006764675807535353135962073523699712640221735992352625531568160079666757322834372260626928858058457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS000G037082E2AtanPositive.hi) = N3.frac (1549635154289) 1099511627776 := root129_rup_cert (1549635154289 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082E2AtanValue.lo = N3.frac (1549635154287) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082E2AtanValue.hi = N3.frac (1549635154289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1549635154287 : Int) * 1099511627776 = (1549635154287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082E2AtanPositive.lo) = q11EdgeS000G037082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1549635154289 : Int) * 1099511627776 = (1549635154289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082E2AtanPositive.hi) = q11EdgeS000G037082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082E2 : EV := ⟨⟨((-92407399285 : Rat) / 137438953472), ((-11550924901 : Rat) / 17179869184)⟩, ⟨((-1962738038539 : Rat) / 2199023255552), ((-1962738035497 : Rat) / 2199023255552)⟩, ⟨((1549635154287 : Rat) / 1099511627776), ((1549635154289 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082E2AtU_exact : edge q11EdgeS000G037082E2U q11EdgeS000G037082Y = q11EdgeS000G037082E2 := by
  refine q11Edge082_exact q11EdgeS000G037082E2U q11EdgeS000G037082Y q11EdgeS000G037082E2LogArgument q11EdgeS000G037082E2AtanArgument q11EdgeS000G037082E2LogValue q11EdgeS000G037082E2AtanValue q11EdgeS000G037082E2
    q11EdgeS000G037082E2LogArgument_exact q11EdgeS000G037082E2AtanArgument_exact q11EdgeS000G037082E2LogValue_exact q11EdgeS000G037082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E2U = N3.frac (505775303208678291881) (1251034646447456845000) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (1251034646447456845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251034646447456844999 rfl
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (505775303208678291881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505775303208678291881 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082E2LogValue.lo = N3.frac (-1962738038539) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082E2LogValue.hi = N3.frac (-1962738035497) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1962738038539 : Int) * (2199023255552 : Int) = (-1962738038539 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.lo) = N3.frac (-1962738038539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1962738035497 : Int) * (2199023255552 : Int) = (-1962738035497 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.hi) = N3.frac (-1962738035497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082E2AtanValue.lo = N3.frac (1549635154287) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082E2AtanValue.hi = N3.frac (1549635154289) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1962738038539 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4161761294091 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4161761294091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (505775303208678291881 : Int) * (-4161761294091 : Int) * (2751054281039231862602926653440000 : Int) = (-2104916080401016872640369978575171 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2104916080401016872640369978575171) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1549635154287 : Int) * (4298522314123799785317072896 : Int) = (398809923287538877246171875 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.lo) = N3.frac (398809923287538877246171875) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2104916080401016872640369978575171 : Int) * 4298522314123799785317072896 + (398809923287538877246171875 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (-1849677729496991991202819978575171 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.lo)) = N3.frac (-1849677729496991991202819978575171) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1962738035497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4161761291049 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4161761291049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (505775303208678291881 : Int) * (-4161761291049 : Int) * (2751054281039231862602926653440000 : Int) = (-2104916078862448400279570614673169 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2104916078862448400279570614673169) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1549635154289 : Int) * (4298522314123799785317072896 : Int) = (398809923288053591851328125 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.hi) = N3.frac (398809923288053591851328125) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2104916078862448400279570614673169 : Int) * 4298522314123799785317072896 + (398809923288053591851328125 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (-1849677727958094101494720614673169 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge77 : ((q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.hi)) = N3.frac (-1849677727958094101494720614673169) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-739259194280 : Int) * 2751054281039231862602926653440000 ≤ (-1849677729496991991202819978575171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1353753874895154587311478935650304 rfl
  have hInt80 : (-1849677729496991991202819978575171 : Int) * 1099511627776 < ((-739259194280 : Int)+1) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1397300406144077275291447717789695 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.lo))) = N3.frac (-739259194280) 1099511627776 := root129_rdn_cert (-739259194280 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-739259193664 : Int)-1) * 2751054281039231862602926653440000 < (-1849677727958094101494720614673169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1491494729771208181551981035257855 rfl
  have hInt84 : (-1849677727958094101494720614673169 : Int) * 1099511627776 ≤ (-739259193664 : Int) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1259559551268023681050945618182144 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.hi))) = N3.frac (-739259193664) 1099511627776 := root129_rup_cert (-739259193664 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082E2.g.lo = N3.frac (-92407399285) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-739259194280 : Int) * 137438953472 = (-92407399285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.lo))) = q11EdgeS000G037082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082E2.g.hi = N3.frac (-11550924901) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-739259193664 : Int) * 17179869184 = (-11550924901 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E2AtanValue.hi))) = q11EdgeS000G037082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082E2.l.lo = N3.frac (-1962738038539) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1962738038539 : Int) * 2199023255552 = (-1962738038539 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.lo) = q11EdgeS000G037082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082E2.l.hi = N3.frac (-1962738035497) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1962738035497 : Int) * 2199023255552 = (-1962738035497 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E2LogValue.hi) = q11EdgeS000G037082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082E2.a.lo = N3.frac (1549635154287) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1549635154287 : Int) * 1099511627776 = (1549635154287 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082E2AtanValue.lo = q11EdgeS000G037082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082E2.a.hi = N3.frac (1549635154289) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1549635154289 : Int) * 1099511627776 = (1549635154289 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082E2AtanValue.hi = q11EdgeS000G037082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082E2_exact : edge (q11EdgeS000G037082X - 2) q11EdgeS000G037082Y = q11EdgeS000G037082E2 := by
  rw [q11EdgeS000G037082E2U_exact]
  exact q11EdgeS000G037082E2AtU_exact

end Li2Lean.P0.Q11Data
end
