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
def q11EdgeS000G037082F00U : Rat := ((3633361919327320404381 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082F00LogArgument : Rat := ((13208101073611795097366975981402141363993161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082F00AtanArgument : Rat := ((3633361919327320404381 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082F00U_exact : q11EdgeS000G037082X + frequencyEdge 0 = q11EdgeS000G037082F00U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 2 + (1 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (3633361919327320404381 : Int) * 1251034646447456845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G037082X + frequencyEdge 0) = N3.frac (3633361919327320404381) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082F00U = N3.frac (3633361919327320404381) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633361919327320404381 : Int) * 1251034646447456845000 = (3633361919327320404381 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X + frequencyEdge 0) = q11EdgeS000G037082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082F00LogArgument_exact : q11EdgeS000G037082F00U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082F00LogArgument := by
  have hBridge1 : q11EdgeS000G037082F00U = N3.frac (3633361919327320404381) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633361919327320404381 : Int) * (3633361919327320404381 : Int) * (1565087686611913347569921368137354025000000 : Int) = (13201318836817909546286350981402141363993161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082F00U * q11EdgeS000G037082F00U) = N3.frac (13201318836817909546286350981402141363993161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00U ^ 2) = (q11EdgeS000G037082F00U * q11EdgeS000G037082F00U) := pow_two q11EdgeS000G037082F00U
  have hBridge8 : (q11EdgeS000G037082F00U ^ 2) = N3.frac (13201318836817909546286350981402141363993161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13201318836817909546286350981402141363993161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (13208101073611795097366975981402141363993161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082F00U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (13208101073611795097366975981402141363993161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082F00LogArgument = N3.frac (13208101073611795097366975981402141363993161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13208101073611795097366975981402141363993161 : Int) * 1565087686611913347569921368137354025000000 = (13208101073611795097366975981402141363993161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082F00U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082F00AtanArgument_exact : q11EdgeS000G037082F00U / q11EdgeS000G037082Y = q11EdgeS000G037082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G037082F00U = N3.frac (3633361919327320404381) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633361919327320404381 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (3633361919327320404381 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082F00U / q11EdgeS000G037082Y) = N3.frac (3633361919327320404381) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082F00AtanArgument = N3.frac (3633361919327320404381) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633361919327320404381 : Int) * 82354336825000000000 = (3633361919327320404381 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082F00U / q11EdgeS000G037082Y) = q11EdgeS000G037082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082F00LogK : Int := 3
def q11EdgeS000G037082F00LogDown : Rat := ((289968990945 : Rat) / 274877906944)
def q11EdgeS000G037082F00LogUp : Rat := ((1159875963781 : Rat) / 1099511627776)
def q11EdgeS000G037082F00LogY : Rat := ((15091084001 : Rat) / 564846897889)
theorem q11EdgeS000G037082F00LogK_exact : logRed q11EdgeS000G037082F00LogArgument = q11EdgeS000G037082F00LogK := by
  have hBridge1 : q11EdgeS000G037082F00LogArgument = N3.frac (13208101073611795097366975981402141363993161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (582108549203058746135785411098046892056441 : Int) * 13208101073611795097366975981402141363993161 + (-4912535329142880201502403888511267864632430 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082F00LogArgument.num = (13208101073611795097366975981402141363993161 : Int) ∧ q11EdgeS000G037082F00LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (582108549203058746135785411098046892056441) (-4912535329142880201502403888511267864632430) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13208101073611795097366975981402141363993161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13208101073611795097366975981402141363993161 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13208101073611795097366975981402141363993161 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12520701492895306780559370945098832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13208101073611795097366975981402141363993161 : Int) * 1 * (12520701492895306780559370945098832200000000 : Int) = (13208101073611795097366975981402141363993161 : Int) * 1565087686611913347569921368137354025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082F00LogArgument / pow2z (3 : Int)) = N3.frac (13208101073611795097366975981402141363993161) (12520701492895306780559370945098832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12520701492895306780559370945098832200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12520701492895306780559370945098832199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13208101073611795097366975981402141363993161 : Int) * 3 ≤ (4 : Int) * 12520701492895306780559370945098832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10458502750745841830136555836188904708020517 rfl
  have hBridge42 : (q11EdgeS000G037082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12520701492895306780559370945098832200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12520701492895306780559370945098832199999999 rfl
  have hInt45 : (2 : Int) * 12520701492895306780559370945098832200000000 ≤ (13208101073611795097366975981402141363993161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14582900235044771730982186054008759691979483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G037082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13208101073611795097366975981402141363993161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G037082F00LogDown_exact : rdn (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK) = q11EdgeS000G037082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogArgument = N3.frac (13208101073611795097366975981402141363993161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12520701492895306780559370945098832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13208101073611795097366975981402141363993161 : Int) * 1 * (12520701492895306780559370945098832200000000 : Int) = (13208101073611795097366975981402141363993161 : Int) * 1565087686611913347569921368137354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK) = N3.frac (13208101073611795097366975981402141363993161) (12520701492895306780559370945098832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12520701492895306780559370945098832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159875963780 : Int) * 12520701492895306780559370945098832200000000 ≤ (13208101073611795097366975981402141363993161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3209252279270830481126088648683650441639936 rfl
  have hInt18 : (13208101073611795097366975981402141363993161 : Int) * 1099511627776 < ((1159875963780 : Int)+1) * 12520701492895306780559370945098832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9311449213624476299433282296415181758360063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK)) = N3.frac (1159875963780) 1099511627776 := root129_rdn_cert (1159875963780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F00LogDown = N3.frac (289968990945) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159875963780 : Int) * 274877906944 = (289968990945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK)) = q11EdgeS000G037082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F00LogUp_exact : rup (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK) = q11EdgeS000G037082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogArgument = N3.frac (13208101073611795097366975981402141363993161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12520701492895306780559370945098832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13208101073611795097366975981402141363993161 : Int) * 1 * (12520701492895306780559370945098832200000000 : Int) = (13208101073611795097366975981402141363993161 : Int) * 1565087686611913347569921368137354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK) = N3.frac (13208101073611795097366975981402141363993161) (12520701492895306780559370945098832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12520701492895306780559370945098832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159875963781 : Int)-1) * 12520701492895306780559370945098832200000000 < (13208101073611795097366975981402141363993161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3209252279270830481126088648683650441639935 rfl
  have hInt18 : (13208101073611795097366975981402141363993161 : Int) * 1099511627776 ≤ (1159875963781 : Int) * 12520701492895306780559370945098832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9311449213624476299433282296415181758360064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK)) = N3.frac (1159875963781) 1099511627776 := root129_rup_cert (1159875963781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F00LogUp = N3.frac (1159875963781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159875963781 : Int) * 1099511627776 = (1159875963781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082F00LogArgument / pow2z q11EdgeS000G037082F00LogK)) = q11EdgeS000G037082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F00LogY_exact : logCoordinate q11EdgeS000G037082F00LogDown = q11EdgeS000G037082F00LogY := by
  have hBridge1 : q11EdgeS000G037082F00LogDown = N3.frac (289968990945) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((289968990945 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15091084001 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082F00LogDown - (1 : Rat)) = N3.frac (15091084001) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((289968990945 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (564846897889 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082F00LogDown + (1 : Rat)) = N3.frac (564846897889) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15091084001 : Int) * 274877906944 * (564846897889 : Int) = (15091084001 : Int) * 274877906944 * (564846897889 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082F00LogDown - (1 : Rat)) / (q11EdgeS000G037082F00LogDown + (1 : Rat))) = N3.frac (15091084001) (564846897889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082F00LogDown = ((q11EdgeS000G037082F00LogDown - (1 : Rat)) / (q11EdgeS000G037082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082F00LogDown = N3.frac (15091084001) (564846897889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt23 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15091084001 : Int) * 564846897889 = (15091084001 : Int) * 564846897889 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082F00LogDown = q11EdgeS000G037082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082F00LogH0 : Rat := ((1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684 : Rat) / 1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495)
def q11EdgeS000G037082F00LogH1 : Rat := ((1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189 : Rat) / 5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095)
def q11EdgeS000G037082F00LogH2 : Rat := ((3216926798103270600247921254825512809628737386283947953659122745438481824 : Rat) / 16076432699661308466627361107126296125770060212830737967234716507873259695)
def q11EdgeS000G037082F00LogH3 : Rat := ((10083223009673508468578181281709693669103874409839 : Rat) / 70543373825826085640373311169879934869945929743413)
def q11EdgeS000G037082F00LogH4 : Rat := ((3511621865950017462731540 : Rat) / 31586149787427812872975779)
def q11EdgeS000G037082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F00LogP1 : Rat := ((227740816325238168001 : Rat) / 319052018054826392656321)
def q11EdgeS000G037082F00LogP2 : Rat := ((51865879420485867655565523556646700336001 : Rat) / 101794190224857266436325124343261089278421255041)
def q11EdgeS000G037082F00LogP3 : Rat := ((11811977718647822220826090421865013511408524480898596386504001 : Rat) / 32477641817497592861873456782073325506606182248142904984312558601764161)
def q11EdgeS000G037082F00LogP4 : Rat := ((2690069448060379442875515140775139336569752902803443369579091582003695806296672001 : Rat) / 10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681)
def q11EdgeS000G037082F00LogP5 : Rat := ((612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001 : Rat) / 3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601)
def q11EdgeS000G037082F00LogP6 : Rat := ((139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001 : Rat) / 1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921)
theorem q11EdgeS000G037082F00LogH6_exact : hsum (q11EdgeS000G037082F00LogY ^ 2) 6 0 = q11EdgeS000G037082F00LogH6 := by
  have hBridge1 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt2 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge6 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge8 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082F00LogH5_exact : hsum (q11EdgeS000G037082F00LogY ^ 2) 5 1 = q11EdgeS000G037082F00LogH5 := by
  have hBridge1 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt2 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge6 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge8 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227740816325238168001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 319052018054826392656321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH6)) = q11EdgeS000G037082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 5 0 q11EdgeS000G037082F00LogH6 q11EdgeS000G037082F00LogH5 q11EdgeS000G037082F00LogH6_exact hBridge32
theorem q11EdgeS000G037082F00LogH4_exact : hsum (q11EdgeS000G037082F00LogY ^ 2) 4 2 = q11EdgeS000G037082F00LogH4 := by
  have hBridge1 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt2 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge6 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge8 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogH4 = N3.frac (3511621865950017462731540) (31586149787427812872975779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3509572198603090319219531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227740816325238168001 : Int) * (1 : Int) * (3509572198603090319219531 : Int) = (227740816325238168001 : Int) * 319052018054826392656321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH5) = N3.frac (227740816325238168001) (3509572198603090319219531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3509572198603090319219531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31586149787427812872975779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3509572198603090319219531 + (227740816325238168001 : Int) * 9) * (31586149787427812872975779 : Int) = (3511621865950017462731540 : Int) * 9 * 3509572198603090319219531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH5)) = N3.frac (3511621865950017462731540) (31586149787427812872975779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31586149787427812872975779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31586149787427812872975779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3511621865950017462731540 : Int) * 31586149787427812872975779 = (3511621865950017462731540 : Int) * 31586149787427812872975779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH5)) = q11EdgeS000G037082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 4 1 q11EdgeS000G037082F00LogH5 q11EdgeS000G037082F00LogH4 q11EdgeS000G037082F00LogH5_exact hBridge32
theorem q11EdgeS000G037082F00LogH3_exact : hsum (q11EdgeS000G037082F00LogY ^ 2) 3 3 = q11EdgeS000G037082F00LogH3 := by
  have hBridge1 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt2 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge6 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge8 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogH3 = N3.frac (10083223009673508468578181281709693669103874409839) (70543373825826085640373311169879934869945929743413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F00LogH4 = N3.frac (3511621865950017462731540) (31586149787427812872975779) := rfl
  have hInt19 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31586149787427812872975779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10077624832260869377196187309982847838563704249059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227740816325238168001 : Int) * (3511621865950017462731540 : Int) * (10077624832260869377196187309982847838563704249059 : Int) = (799739630377013054570567389549404362881451540 : Int) * 319052018054826392656321 * 31586149787427812872975779 := rfl
  have hBridge23 : ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH4) = N3.frac (799739630377013054570567389549404362881451540) (10077624832260869377196187309982847838563704249059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10077624832260869377196187309982847838563704249059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70543373825826085640373311169879934869945929743413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10077624832260869377196187309982847838563704249059 + (799739630377013054570567389549404362881451540 : Int) * 7) * (70543373825826085640373311169879934869945929743413 : Int) = (10083223009673508468578181281709693669103874409839 : Int) * 7 * 10077624832260869377196187309982847838563704249059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH4)) = N3.frac (10083223009673508468578181281709693669103874409839) (70543373825826085640373311169879934869945929743413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70543373825826085640373311169879934869945929743413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70543373825826085640373311169879934869945929743413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10083223009673508468578181281709693669103874409839 : Int) * 70543373825826085640373311169879934869945929743413 = (10083223009673508468578181281709693669103874409839 : Int) * 70543373825826085640373311169879934869945929743413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH4)) = q11EdgeS000G037082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 3 2 q11EdgeS000G037082F00LogH4 q11EdgeS000G037082F00LogH3 q11EdgeS000G037082F00LogH4_exact hBridge32
theorem q11EdgeS000G037082F00LogH2_exact : hsum (q11EdgeS000G037082F00LogY ^ 2) 2 4 = q11EdgeS000G037082F00LogH2 := by
  have hBridge1 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt2 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge6 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge8 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogH2 = N3.frac (3216926798103270600247921254825512809628737386283947953659122745438481824) (16076432699661308466627361107126296125770060212830737967234716507873259695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F00LogH3 = N3.frac (10083223009673508468578181281709693669103874409839) (70543373825826085640373311169879934869945929743413) := rfl
  have hInt19 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70543373825826085640373311169879934869945929743413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3215286539932261693325472221425259225154012042566147593446943301574651939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227740816325238168001 : Int) * (10083223009673508468578181281709693669103874409839 : Int) * (3215286539932261693325472221425259225154012042566147593446943301574651939 : Int) = (328051634201781384489806680050716894945068743560072042435888772765977 : Int) * 319052018054826392656321 * 70543373825826085640373311169879934869945929743413 := rfl
  have hBridge23 : ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH3) = N3.frac (328051634201781384489806680050716894945068743560072042435888772765977) (3215286539932261693325472221425259225154012042566147593446943301574651939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3215286539932261693325472221425259225154012042566147593446943301574651939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16076432699661308466627361107126296125770060212830737967234716507873259695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3215286539932261693325472221425259225154012042566147593446943301574651939 + (328051634201781384489806680050716894945068743560072042435888772765977 : Int) * 5) * (16076432699661308466627361107126296125770060212830737967234716507873259695 : Int) = (3216926798103270600247921254825512809628737386283947953659122745438481824 : Int) * 5 * 3215286539932261693325472221425259225154012042566147593446943301574651939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH3)) = N3.frac (3216926798103270600247921254825512809628737386283947953659122745438481824) (16076432699661308466627361107126296125770060212830737967234716507873259695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16076432699661308466627361107126296125770060212830737967234716507873259695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16076432699661308466627361107126296125770060212830737967234716507873259695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3216926798103270600247921254825512809628737386283947953659122745438481824 : Int) * 16076432699661308466627361107126296125770060212830737967234716507873259695 = (3216926798103270600247921254825512809628737386283947953659122745438481824 : Int) * 16076432699661308466627361107126296125770060212830737967234716507873259695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH3)) = q11EdgeS000G037082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 2 3 q11EdgeS000G037082F00LogH3 q11EdgeS000G037082F00LogH2 q11EdgeS000G037082F00LogH3_exact hBridge32
theorem q11EdgeS000G037082F00LogH1_exact : hsum (q11EdgeS000G037082F00LogY ^ 2) 1 5 = q11EdgeS000G037082F00LogH1 := by
  have hBridge1 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt2 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge6 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge8 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogH1 = N3.frac (1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189) (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F00LogH2 = N3.frac (3216926798103270600247921254825512809628737386283947953659122745438481824) (16076432699661308466627361107126296125770060212830737967234716507873259695) := rfl
  have hInt19 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16076432699661308466627361107126296125770060212830737967234716507873259695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227740816325238168001 : Int) * (3216926798103270600247921254825512809628737386283947953659122745438481824 : Int) * (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) = (732625535058573477177701920508703750211260176521022335145587097532046054566129691884496913824 : Int) * 319052018054826392656321 * 16076432699661308466627361107126296125770060212830737967234716507873259695 := rfl
  have hBridge23 : ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH2) = N3.frac (732625535058573477177701920508703750211260176521022335145587097532046054566129691884496913824) (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 + (732625535058573477177701920508703750211260176521022335145587097532046054566129691884496913824 : Int) * 3) * (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) = (1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189 : Int) * 3 * 5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH2)) = N3.frac (1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189) (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189 : Int) * 5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 = (1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189 : Int) * 5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH2)) = q11EdgeS000G037082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 1 4 q11EdgeS000G037082F00LogH2 q11EdgeS000G037082F00LogH1 q11EdgeS000G037082F00LogH2_exact hBridge32
theorem q11EdgeS000G037082F00LogH0_exact : hsum (q11EdgeS000G037082F00LogY ^ 2) 0 6 = q11EdgeS000G037082F00LogH0 := by
  have hBridge1 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt2 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge6 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge8 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F00LogH0 = N3.frac (1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684) (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F00LogH1 = N3.frac (1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189) (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095) := rfl
  have hInt19 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227740816325238168001 : Int) * (1710472057518238971644675957367841774384449956501502643511561367057883009584833231531803202341189 : Int) * (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) = (389544302680713476689492506367970092156810167576852390574092950147196604320378722735725275071103833767737424504093189 : Int) * 319052018054826392656321 * 5129218295949541194502494766341999211902716088974944863529247339881052890590801305519756116282095 := rfl
  have hBridge23 : ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH1) = N3.frac (389544302680713476689492506367970092156810167576852390574092950147196604320378722735725275071103833767737424504093189) (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 + (389544302680713476689492506367970092156810167576852390574092950147196604320378722735725275071103833767737424504093189 : Int) * 1) * (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) = (1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684 : Int) * 1 * 1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH1)) = N3.frac (1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684) (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684 : Int) * 1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 = (1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684 : Int) * 1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F00LogY ^ 2) * q11EdgeS000G037082F00LogH1)) = q11EdgeS000G037082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 0 5 q11EdgeS000G037082F00LogH1 q11EdgeS000G037082F00LogH0 q11EdgeS000G037082F00LogH1_exact hBridge32
theorem q11EdgeS000G037082F00LogP0_exact : (q11EdgeS000G037082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F00LogP0 := by
  have hBridge1 : q11EdgeS000G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082F00LogP1_exact : (q11EdgeS000G037082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F00LogP1 := by
  have hBridge1 : q11EdgeS000G037082F00LogP1 = N3.frac (227740816325238168001) (319052018054826392656321) := rfl
  have hBridge2 : q11EdgeS000G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt4 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge8 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge10 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (227740816325238168001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 1 * 319052018054826392656321 := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogP0 * (q11EdgeS000G037082F00LogY ^ 2)) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227740816325238168001 : Int) * 319052018054826392656321 = (227740816325238168001 : Int) * 319052018054826392656321 := rfl
  have hBridge19 : (q11EdgeS000G037082F00LogP0 * (q11EdgeS000G037082F00LogY ^ 2)) = q11EdgeS000G037082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 0 q11EdgeS000G037082F00LogP0 q11EdgeS000G037082F00LogP1 q11EdgeS000G037082F00LogP0_exact hBridge19
theorem q11EdgeS000G037082F00LogP2_exact : (q11EdgeS000G037082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F00LogP2 := by
  have hBridge1 : q11EdgeS000G037082F00LogP2 = N3.frac (51865879420485867655565523556646700336001) (101794190224857266436325124343261089278421255041) := rfl
  have hBridge2 : q11EdgeS000G037082F00LogP1 = N3.frac (227740816325238168001) (319052018054826392656321) := rfl
  have hBridge3 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt4 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge8 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge10 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge9.trans hBridge8
  have hInt11 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101794190224857266436325124343261089278421255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227740816325238168001 : Int) * (227740816325238168001 : Int) * (101794190224857266436325124343261089278421255041 : Int) = (51865879420485867655565523556646700336001 : Int) * 319052018054826392656321 * 319052018054826392656321 := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogP1 * (q11EdgeS000G037082F00LogY ^ 2)) = N3.frac (51865879420485867655565523556646700336001) (101794190224857266436325124343261089278421255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101794190224857266436325124343261089278421255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101794190224857266436325124343261089278421255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51865879420485867655565523556646700336001 : Int) * 101794190224857266436325124343261089278421255041 = (51865879420485867655565523556646700336001 : Int) * 101794190224857266436325124343261089278421255041 := rfl
  have hBridge19 : (q11EdgeS000G037082F00LogP1 * (q11EdgeS000G037082F00LogY ^ 2)) = q11EdgeS000G037082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 1 q11EdgeS000G037082F00LogP1 q11EdgeS000G037082F00LogP2 q11EdgeS000G037082F00LogP1_exact hBridge19
theorem q11EdgeS000G037082F00LogP3_exact : (q11EdgeS000G037082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F00LogP3 := by
  have hBridge1 : q11EdgeS000G037082F00LogP3 = N3.frac (11811977718647822220826090421865013511408524480898596386504001) (32477641817497592861873456782073325506606182248142904984312558601764161) := rfl
  have hBridge2 : q11EdgeS000G037082F00LogP2 = N3.frac (51865879420485867655565523556646700336001) (101794190224857266436325124343261089278421255041) := rfl
  have hBridge3 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt4 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge8 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge10 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge9.trans hBridge8
  have hInt11 : (101794190224857266436325124343261089278421255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32477641817497592861873456782073325506606182248142904984312558601764161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51865879420485867655565523556646700336001 : Int) * (227740816325238168001 : Int) * (32477641817497592861873456782073325506606182248142904984312558601764161 : Int) = (11811977718647822220826090421865013511408524480898596386504001 : Int) * 101794190224857266436325124343261089278421255041 * 319052018054826392656321 := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogP2 * (q11EdgeS000G037082F00LogY ^ 2)) = N3.frac (11811977718647822220826090421865013511408524480898596386504001) (32477641817497592861873456782073325506606182248142904984312558601764161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32477641817497592861873456782073325506606182248142904984312558601764161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32477641817497592861873456782073325506606182248142904984312558601764161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11811977718647822220826090421865013511408524480898596386504001 : Int) * 32477641817497592861873456782073325506606182248142904984312558601764161 = (11811977718647822220826090421865013511408524480898596386504001 : Int) * 32477641817497592861873456782073325506606182248142904984312558601764161 := rfl
  have hBridge19 : (q11EdgeS000G037082F00LogP2 * (q11EdgeS000G037082F00LogY ^ 2)) = q11EdgeS000G037082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 2 q11EdgeS000G037082F00LogP2 q11EdgeS000G037082F00LogP3 q11EdgeS000G037082F00LogP2_exact hBridge19
theorem q11EdgeS000G037082F00LogP4_exact : (q11EdgeS000G037082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F00LogP4 := by
  have hBridge1 : q11EdgeS000G037082F00LogP4 = N3.frac (2690069448060379442875515140775139336569752902803443369579091582003695806296672001) (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681) := rfl
  have hBridge2 : q11EdgeS000G037082F00LogP3 = N3.frac (11811977718647822220826090421865013511408524480898596386504001) (32477641817497592861873456782073325506606182248142904984312558601764161) := rfl
  have hBridge3 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt4 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge8 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge10 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge9.trans hBridge8
  have hInt11 : (32477641817497592861873456782073325506606182248142904984312558601764161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11811977718647822220826090421865013511408524480898596386504001 : Int) * (227740816325238168001 : Int) * (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 : Int) = (2690069448060379442875515140775139336569752902803443369579091582003695806296672001 : Int) * 32477641817497592861873456782073325506606182248142904984312558601764161 * 319052018054826392656321 := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogP3 * (q11EdgeS000G037082F00LogY ^ 2)) = N3.frac (2690069448060379442875515140775139336569752902803443369579091582003695806296672001) (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2690069448060379442875515140775139336569752902803443369579091582003695806296672001 : Int) * 10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 = (2690069448060379442875515140775139336569752902803443369579091582003695806296672001 : Int) * 10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 := rfl
  have hBridge19 : (q11EdgeS000G037082F00LogP3 * (q11EdgeS000G037082F00LogY ^ 2)) = q11EdgeS000G037082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 3 q11EdgeS000G037082F00LogP3 q11EdgeS000G037082F00LogP4 q11EdgeS000G037082F00LogP3_exact hBridge19
theorem q11EdgeS000G037082F00LogP5_exact : (q11EdgeS000G037082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F00LogP5 := by
  have hBridge1 : q11EdgeS000G037082F00LogP5 = N3.frac (612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001) (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601) := rfl
  have hBridge2 : q11EdgeS000G037082F00LogP4 = N3.frac (2690069448060379442875515140775139336569752902803443369579091582003695806296672001) (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681) := rfl
  have hBridge3 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt4 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge8 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge10 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge9.trans hBridge8
  have hInt11 : (10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2690069448060379442875515140775139336569752902803443369579091582003695806296672001 : Int) * (227740816325238168001 : Int) * (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 : Int) = (612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001 : Int) * 10362057163534426655560595487559594367480234523181706795008580484608187657759194556605567911681 * 319052018054826392656321 := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogP4 * (q11EdgeS000G037082F00LogY ^ 2)) = N3.frac (612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001) (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001 : Int) * 3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 = (612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001 : Int) * 3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 := rfl
  have hBridge19 : (q11EdgeS000G037082F00LogP4 * (q11EdgeS000G037082F00LogY ^ 2)) = q11EdgeS000G037082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 4 q11EdgeS000G037082F00LogP4 q11EdgeS000G037082F00LogP5 q11EdgeS000G037082F00LogP4_exact hBridge19
theorem q11EdgeS000G037082F00LogP6_exact : (q11EdgeS000G037082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F00LogP6 := by
  have hBridge1 : q11EdgeS000G037082F00LogP6 = N3.frac (139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001) (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921) := rfl
  have hBridge2 : q11EdgeS000G037082F00LogP5 = N3.frac (612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001) (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601) := rfl
  have hBridge3 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hInt4 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge8 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge10 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge9.trans hBridge8
  have hInt11 : (3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612638612072853690672714237414238680908938099914281858254775631940706718546464904443308977908430840001 : Int) * (227740816325238168001 : Int) * (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 : Int) = (139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001 : Int) * 3306035249225129051704781212528675103164561434877455258710688277391005273950269396512019446350764208552366822314385601 * 319052018054826392656321 := rfl
  have hBridge15 : (q11EdgeS000G037082F00LogP5 * (q11EdgeS000G037082F00LogY ^ 2)) = N3.frac (139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001) (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001 : Int) * 1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 = (139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001 : Int) * 1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 := rfl
  have hBridge19 : (q11EdgeS000G037082F00LogP5 * (q11EdgeS000G037082F00LogY ^ 2)) = q11EdgeS000G037082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00LogY ^ 2) 5 q11EdgeS000G037082F00LogP5 q11EdgeS000G037082F00LogP6 q11EdgeS000G037082F00LogP5_exact hBridge19
def q11EdgeS000G037082F00LogPositive : QI := ⟨((2345135714015 : Rat) / 1099511627776), ((2345135714017 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F00LogPositive_exact : logPos q11EdgeS000G037082F00LogArgument q11EdgeS000G037082F00LogK = q11EdgeS000G037082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082F00LogArgument q11EdgeS000G037082F00LogK q11EdgeS000G037082F00LogDown q11EdgeS000G037082F00LogUp q11EdgeS000G037082F00LogY q11EdgeS000G037082F00LogH0 q11EdgeS000G037082F00LogP6 q11EdgeS000G037082F00LogPositive
    q11EdgeS000G037082F00LogDown_exact q11EdgeS000G037082F00LogUp_exact q11EdgeS000G037082F00LogY_exact q11EdgeS000G037082F00LogH0_exact q11EdgeS000G037082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F00LogDown = N3.frac (289968990945) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G037082F00LogUp = N3.frac (1159875963781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082F00LogY = N3.frac (15091084001) (564846897889) := rfl
  have hBridge7 : q11EdgeS000G037082F00LogH0 = N3.frac (1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684) (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495) := rfl
  have hBridge8 : q11EdgeS000G037082F00LogP6 = N3.frac (139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001) (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (289968990945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289968990944 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (564846897889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564846897888 rfl
  have hInt15 : (0 : Int) * 564846897889 ≤ (15091084001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15091084001 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G037082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15091084001 : Int) * (1636876992669119594070556192708062146158614720431917205452364790258694807209703729996185351218699387067189314470124965684 : Int) * (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 : Int) = (24702248195673944992833785024948109517607994215833193548958812253888709856224139411695456544807080172198166975638260662104486421684 : Int) * 564846897889 * 1636487448366438880593866700201694176066457910264340353061790697308547610605383351273449625943628283233421577045620872495 := rfl
  have hBridge21 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0) = N3.frac (24702248195673944992833785024948109517607994215833193548958812253888709856224139411695456544807080172198166975638260662104486421684) (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (24702248195673944992833785024948109517607994215833193548958812253888709856224139411695456544807080172198166975638260662104486421684 : Int) * (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 : Int) = (49404496391347889985667570049896219035215988431666387097917624507777419712448278823390913089614160344396333951276521324208972843368 : Int) * 1 * 924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) = N3.frac (49404496391347889985667570049896219035215988431666387097917624507777419712448278823390913089614160344396333951276521324208972843368) (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (595798936503745958959961398895738274900747544664099746740842595313826162834942041818843905122959163217444327879841372914267036743480635753415101119292769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15091084001 : Int) * (139522817625832610799665784862041567063761944498941921575369865029425397340146764650565787484975349518727007950534789008001 : Int) * (595798936503745958959961398895738274900747544664099746740842595313826162834942041818843905122959163217444327879841372914267036743480635753415101119292769 : Int) = (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001 : Int) * 564846897889 * 1054797218025668346966491768551801201907277674517400941117099132547283930640777915930008796456540228046220576381693888478493615387781464033921 := rfl
  have hBridge31 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) = N3.frac (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001) (595798936503745958959961398895738274900747544664099746740842595313826162834942041818843905122959163217444327879841372914267036743480635753415101119292769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (564846897889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15091084001 : Int) * (15091084001 : Int) * (319052018054826392656321 : Int) = (227740816325238168001 : Int) * 564846897889 * 564846897889 := rfl
  have hBridge36 : (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) = N3.frac (227740816325238168001) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G037082F00LogY ^ 2) = (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogY) := pow_two q11EdgeS000G037082F00LogY
  have hBridge38 : (q11EdgeS000G037082F00LogY ^ 2) = N3.frac (227740816325238168001) (319052018054826392656321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 319052018054826392656321 - (227740816325238168001 : Int) * 1) * (319052018054826392656321 : Int) = (318824277238501154488320 : Int) * 1 * 319052018054826392656321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2)) = N3.frac (318824277238501154488320) (319052018054826392656321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (595798936503745958959961398895738274900747544664099746740842595313826162834942041818843905122959163217444327879841372914267036743480635753415101119292769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (319052018054826392656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595373652448210679268558799118809067567525860731442555958176083566849883961675803188475742864651724932028554819073285553390894973329003428628060941844480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318824277238501154488320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001 : Int) * 319052018054826392656321 * (595373652448210679268558799118809067567525860731442555958176083566849883961675803188475742864651724932028554819073285553390894973329003428628060941844480 : Int) = (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001 : Int) * 595798936503745958959961398895738274900747544664099746740842595313826162834942041818843905122959163217444327879841372914267036743480635753415101119292769 * (318824277238501154488320 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))) = N3.frac (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001) (595373652448210679268558799118809067567525860731442555958176083566849883961675803188475742864651724932028554819073285553390894973329003428628060941844480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (595373652448210679268558799118809067567525860731442555958176083566849883961675803188475742864651724932028554819073285553390894973329003428628060941844480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001 : Int) * (297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 : Int) = (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001 : Int) * 1 * 595373652448210679268558799118809067567525860731442555958176083566849883961675803188475742864651724932028554819073285553390894973329003428628060941844480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2)))) = N3.frac (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001) (297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G037082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G037082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G037082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G037082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159875963781 : Int) * 274877906944 - (289968990945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G037082F00LogUp - q11EdgeS000G037082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159875963780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289968990945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1159875963780 : Int) = (1 : Int) * 1099511627776 * (289968990945 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G037082F00LogUp - q11EdgeS000G037082F00LogDown) / q11EdgeS000G037082F00LogDown) = N3.frac (1) (1159875963780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((49404496391347889985667570049896219035215988431666387097917624507777419712448278823390913089614160344396333951276521324208972843368 : Int) * 297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 - (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001 : Int) * 924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055) * (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 : Int) = (525045095143454316810733979437853654334739383226987482703723080427979507875749436500536357163286071124306681875496241621300883671433656600567528632479359 : Int) * 924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 * 297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) = N3.frac (525045095143454316810733979437853654334739383226987482703723080427979507875749436500536357163286071124306681875496241621300883671433656600567528632479359) (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G037082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((525045095143454316810733979437853654334739383226987482703723080427979507875749436500536357163286071124306681875496241621300883671433656600567528632479359 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920) * (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 : Int) = (1998213075596244614752512620958035985470978226132336929086041811900532183203387684249479386634849148511631879394627808301810567560442893424915932492064073385008227340367 : Int) * 9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) + ((q11EdgeS000G037082F00LogK : Rat) * L2.lo)) = N3.frac (1998213075596244614752512620958035985470978226132336929086041811900532183203387684249479386634849148511631879394627808301810567560442893424915932492064073385008227340367) (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1964733053079095241586244037092069922972835340413760434661981075770604617073530150521969951453350692275694230902941842326189953411985711314472601108086784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((49404496391347889985667570049896219035215988431666387097917624507777419712448278823390913089614160344396333951276521324208972843368 : Int) * 297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 + (2105550560847643317142896142078663484912906427500632394114260885803091008022956795010065711112477525001444199568915353792554552092001 : Int) * 924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055) * (1964733053079095241586244037092069922972835340413760434661981075770604617073530150521969951453350692275694230902941842326189953411985711314472601108086784 : Int) = (105009019028690863389940063290759622653234105720835854541594980928604249177458130992708072738560243918994203761783951654279240168596413990175225814110285 : Int) * 924364858644068062241363287688503725973416538916998180403835498510131299334513903290454818982165850169720848281577159260790353663055 * 297686826224105339634279399559404533783762930365721277979088041783424941980837901594237871432325862466014277409536642776695447486664501714314030470922240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) = N3.frac (105009019028690863389940063290759622653234105720835854541594980928604249177458130992708072738560243918994203761783951654279240168596413990175225814110285) (1964733053079095241586244037092069922972835340413760434661981075770604617073530150521969951453350692275694230902941842326189953411985711314472601108086784) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1964733053079095241586244037092069922972835340413760434661981075770604617073530150521969951453350692275694230902941842326189953411985711314472601108086784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159875963780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((105009019028690863389940063290759622653234105720835854541594980928604249177458130992708072738560243918994203761783951654279240168596413990175225814110285 : Int) * 1159875963780 + (1 : Int) * 1964733053079095241586244037092069922972835340413760434661981075770604617073530150521969951453350692275694230902941842326189953411985711314472601108086784) * (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 : Int) = (525045095151923899536255911614810908528201809539069874948047477322116673170629045694863507754006148099491557120870664069409537799410183239612331797909889 : Int) * 1964733053079095241586244037092069922972835340413760434661981075770604617073530150521969951453350692275694230902941842326189953411985711314472601108086784 * 1159875963780 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) + ((q11EdgeS000G037082F00LogUp - q11EdgeS000G037082F00LogDown) / q11EdgeS000G037082F00LogDown)) = N3.frac (525045095151923899536255911614810908528201809539069874948047477322116673170629045694863507754006148099491557120870664069409537799410183239612331797909889) (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G037082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((525045095151923899536255911614810908528201809539069874948047477322116673170629045694863507754006148099491557120870664069409537799410183239612331797909889 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920) * (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 : Int) = (1998213075597052337106924025374420079977933953410899803030221053748556892124325158054991454415040858910593368549174038888076519441042931407278455806216821079950424092593 : Int) * 9823665265395476207931220185460349614864176702068802173309905378853023085367650752609849757266753461378471154514709211630949767059928556572363005540433920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) + ((q11EdgeS000G037082F00LogUp - q11EdgeS000G037082F00LogDown) / q11EdgeS000G037082F00LogDown)) + ((q11EdgeS000G037082F00LogK : Rat) * L2.hi)) = N3.frac (1998213075597052337106924025374420079977933953410899803030221053748556892124325158054991454415040858910593368549174038888076519441042931407278455806216821079950424092593) (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345135714015 : Int) * 936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 ≤ (1998213075596244614752512620958035985470978226132336929086041811900532183203387684249479386634849148511631879394627808301810567560442893424915932492064073385008227340367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 705855844340529049677152760446163903106914873869552384739153782041206681399804378054564592137949149385653800534447787926217614405223137407117886759514398159187363233792 rfl
  have hInt114 : (1998213075596244614752512620958035985470978226132336929086041811900532183203387684249479386634849148511631879394627808301810567560442893424915932492064073385008227340367 : Int) * 1099511627776 < ((2345135714015 : Int)+1) * 936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231001881317456275938846479042471123335057544159164863539455053069745990163120078790704587899239710685382648374807164660046973670407866599493270232485601840812636766207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) + ((q11EdgeS000G037082F00LogK : Rat) * L2.lo))) = N3.frac (2345135714015) 1099511627776 := root129_rdn_cert (2345135714015 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345135714017 : Int)-1) * 936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 < (1998213075597052337106924025374420079977933953410899803030221053748556892124325158054991454415040858910593368549174038888076519441042931407278455806216821079950424092593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657098239372490168297864556336240731083534576166050701091771062858804321652814807419525882204493609566713374175508377224589183924436920683344566136441031428457174663167 rfl
  have hInt118 : (1998213075597052337106924025374420079977933953410899803030221053748556892124325158054991454415040858910593368549174038888076519441042931407278455806216821079950424092593 : Int) * 1099511627776 ≤ (2345135714017 : Int) * 936857725657985325615999239488635026441972418028717248278608835110952671562924456845269180037188860071036448909254952586264588075631004006611156992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279759486285495157318134683152394295358437841862666547186837772252148349910109649425743297832695250504323074733746575361675404151194083323266590855558968571542825336832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) + ((q11EdgeS000G037082F00LogUp - q11EdgeS000G037082F00LogDown) / q11EdgeS000G037082F00LogDown)) + ((q11EdgeS000G037082F00LogK : Rat) * L2.hi))) = N3.frac (2345135714017) 1099511627776 := root129_rup_cert (2345135714017 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G037082F00LogPositive.lo = N3.frac (2345135714015) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G037082F00LogPositive.hi = N3.frac (2345135714017) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345135714015 : Int) * 1099511627776 = (2345135714015 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) + ((q11EdgeS000G037082F00LogK : Rat) * L2.lo))) = q11EdgeS000G037082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345135714017 : Int) * 1099511627776 = (2345135714017 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F00LogY * q11EdgeS000G037082F00LogP6) / ((1 : Rat) - (q11EdgeS000G037082F00LogY ^ 2))))) + ((q11EdgeS000G037082F00LogUp - q11EdgeS000G037082F00LogDown) / q11EdgeS000G037082F00LogDown)) + ((q11EdgeS000G037082F00LogK : Rat) * L2.hi))) = q11EdgeS000G037082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G037082F00LogValue : QI := ⟨((2345135714015 : Rat) / 1099511627776), ((2345135714017 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F00LogValue_exact : logI q11EdgeS000G037082F00LogArgument = q11EdgeS000G037082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082F00LogArgument q11EdgeS000G037082F00LogK q11EdgeS000G037082F00LogPositive q11EdgeS000G037082F00LogValue q11EdgeS000G037082F00LogK_exact q11EdgeS000G037082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F00LogArgument = N3.frac (13208101073611795097366975981402141363993161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (13208101073611795097366975981402141363993161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13208101073611795097366975981402141363993160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F00LogPositive.lo = N3.frac (2345135714015) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082F00LogPositive.hi = N3.frac (2345135714017) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082F00LogValue.lo = N3.frac (2345135714015) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082F00LogValue.hi = N3.frac (2345135714017) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345135714015 : Int) * 1099511627776 = (2345135714015 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082F00LogPositive.lo = q11EdgeS000G037082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345135714017 : Int) * 1099511627776 = (2345135714017 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082F00LogPositive.hi = q11EdgeS000G037082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082F00AtanMagnitude : Rat := ((3633361919327320404381 : Rat) / 82354336825000000000)
def q11EdgeS000G037082F00AtanReduced : Rat := ((82354336825000000000 : Rat) / 3633361919327320404381)
def q11EdgeS000G037082F00AtanRatio : Rat := ((82354336825000000000 : Rat) / 3633361919327320404381)
def q11EdgeS000G037082F00AtanDown : Rat := ((6230424669 : Rat) / 274877906944)
def q11EdgeS000G037082F00AtanUp : Rat := ((24921698677 : Rat) / 1099511627776)
def q11EdgeS000G037082F00AtanIndex : Nat := 0
theorem q11EdgeS000G037082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082F00AtanArgument = q11EdgeS000G037082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082F00AtanArgument = N3.frac (3633361919327320404381) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (3633361919327320404381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633361919327320404381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082F00AtanMagnitude = N3.frac (3633361919327320404381) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633361919327320404381 : Int) * 82354336825000000000 = (3633361919327320404381 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082F00AtanArgument = q11EdgeS000G037082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082F00AtanMagnitude = q11EdgeS000G037082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G037082F00AtanMagnitude = N3.frac (3633361919327320404381) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (3633361919327320404381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3551007582502320404380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (3633361919327320404381 : Int) = (82354336825000000000 : Int) * 1 * (3633361919327320404381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082F00AtanMagnitude) = N3.frac (82354336825000000000) (3633361919327320404381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082F00AtanReduced = N3.frac (82354336825000000000) (3633361919327320404381) := rfl
  have hInt14 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 3633361919327320404381 = (82354336825000000000 : Int) * 3633361919327320404381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082F00AtanMagnitude) = q11EdgeS000G037082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082F00AtanIndex_exact : atIdx q11EdgeS000G037082F00AtanReduced = q11EdgeS000G037082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G037082F00AtanReduced = N3.frac (82354336825000000000) (3633361919327320404381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633361919327320404381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633361919327320404380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 3633361919327320404381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2974527224727320404380 rfl
  have hBridge13 : q11EdgeS000G037082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082F00AtanIndex]
theorem q11EdgeS000G037082F00AtanRatio_exact : (q11EdgeS000G037082F00AtanReduced - (q11EdgeS000G037082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082F00AtanReduced * ((q11EdgeS000G037082F00AtanIndex : Rat) / 4)) = q11EdgeS000G037082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G037082F00AtanReduced = N3.frac (82354336825000000000) (3633361919327320404381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 3633361919327320404381) * (3633361919327320404381 : Int) = (82354336825000000000 : Int) * 3633361919327320404381 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082F00AtanReduced - ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (3633361919327320404381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633361919327320404381 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082F00AtanReduced * ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082F00AtanReduced * ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (3633361919327320404381 : Int) = (82354336825000000000 : Int) * 3633361919327320404381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F00AtanReduced - ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F00AtanReduced * ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (3633361919327320404381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082F00AtanRatio = N3.frac (82354336825000000000) (3633361919327320404381) := rfl
  have hInt35 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633361919327320404381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 3633361919327320404381 = (82354336825000000000 : Int) * 3633361919327320404381 := rfl
  have hBridge38 : ((q11EdgeS000G037082F00AtanReduced - ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F00AtanReduced * ((q11EdgeS000G037082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082F00AtanDown_exact : rdn q11EdgeS000G037082F00AtanRatio = q11EdgeS000G037082F00AtanDown := by
  have hBridge1 : q11EdgeS000G037082F00AtanRatio = N3.frac (82354336825000000000) (3633361919327320404381) := rfl
  have hInt2 : 0 < (3633361919327320404381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24921698676 : Int) * 3633361919327320404381 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2540229918710247700444 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((24921698676 : Int)+1) * 3633361919327320404381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093132000617072703936 rfl
  have hBridge5 : (rdn q11EdgeS000G037082F00AtanRatio) = N3.frac (24921698676) 1099511627776 := root129_rdn_cert (24921698676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24921698676 : Int) * 274877906944 = (6230424669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082F00AtanRatio) = q11EdgeS000G037082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082F00AtanUp_exact : rup q11EdgeS000G037082F00AtanRatio = q11EdgeS000G037082F00AtanUp := by
  have hBridge1 : q11EdgeS000G037082F00AtanRatio = N3.frac (82354336825000000000) (3633361919327320404381) := rfl
  have hInt2 : 0 < (3633361919327320404381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24921698677 : Int)-1) * 3633361919327320404381 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2540229918710247700443 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (24921698677 : Int) * 3633361919327320404381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1093132000617072703937 rfl
  have hBridge5 : (rup q11EdgeS000G037082F00AtanRatio) = N3.frac (24921698677) 1099511627776 := root129_rup_cert (24921698677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F00AtanUp = N3.frac (24921698677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24921698677 : Int) * 1099511627776 = (24921698677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082F00AtanRatio) = q11EdgeS000G037082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082F00AtanH0 : Rat := ((135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931 : Rat) / (55 * 2 ^ 380))
def q11EdgeS000G037082F00AtanH1 : Rat := ((1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127 : Rat) / (165 * 2 ^ 304))
def q11EdgeS000G037082F00AtanH2 : Rat := ((4743210066281746631130791120730488906112946153438602913843937214524291 : Rat) / (55 * 2 ^ 228))
def q11EdgeS000G037082F00AtanH3 : Rat := ((62773815414656044767123766925563954835089055415 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G037082F00AtanH4 : Rat := ((830787137261052803774447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G037082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F00AtanP1 : Rat := ((38818191556083759561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G037082F00AtanP2 : Rat := ((1506851995684812490503095949496058912721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G037082F00AtanP3 : Rat := ((58493269415160149917941143167157572526935531249635648275481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G037082F00AtanP4 : Rat := ((2270602936899302160499985517498164114562065689603662430736633779347940695623841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G037082F00AtanP5 : Rat := ((88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G037082F00AtanP6 : Rat := ((3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G037082F00AtanH6_exact : hsum (-q11EdgeS000G037082F00AtanDown ^ 2) 6 0 = q11EdgeS000G037082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge8 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (-38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082F00AtanH5_exact : hsum (-q11EdgeS000G037082F00AtanDown ^ 2) 5 1 = q11EdgeS000G037082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge8 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (-38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38818191556083759561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH6)) = q11EdgeS000G037082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F00AtanDown ^ 2) 5 0 q11EdgeS000G037082F00AtanH6 q11EdgeS000G037082F00AtanH5 q11EdgeS000G037082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0418aacf37f185df : q11EdgeS000G037082F00AtanH4 = N3.frac (830787137261052803774447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanH4_exact : hsum (-q11EdgeS000G037082F00AtanDown ^ 2) 4 2 = q11EdgeS000G037082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge8 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (-38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F00AtanH4 = N3.frac (830787137261052803774447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0418aacf37f185df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38818191556083759561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-38818191556083759561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH5) = N3.frac (-38818191556083759561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-38818191556083759561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830787137261052803774447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH5)) = N3.frac (830787137261052803774447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830787137261052803774447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830787137261052803774447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH5)) = q11EdgeS000G037082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F00AtanDown ^ 2) 4 1 q11EdgeS000G037082F00AtanH5 q11EdgeS000G037082F00AtanH4 q11EdgeS000G037082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8cb84d60f397fd95 : q11EdgeS000G037082F00AtanH3 = N3.frac (62773815414656044767123766925563954835089055415) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanH3_exact : hsum (-q11EdgeS000G037082F00AtanDown ^ 2) 3 3 = q11EdgeS000G037082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge8 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (-38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F00AtanH3 = N3.frac (62773815414656044767123766925563954835089055415) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8cb84d60f397fd95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F00AtanH4 = N3.frac (830787137261052803774447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0418aacf37f185df
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38818191556083759561 : Int) * (830787137261052803774447 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-3583294915169999920116532887690166535970863 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH4) = N3.frac (-3583294915169999920116532887690166535970863) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-3583294915169999920116532887690166535970863 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62773815414656044767123766925563954835089055415 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH4)) = N3.frac (62773815414656044767123766925563954835089055415) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62773815414656044767123766925563954835089055415 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62773815414656044767123766925563954835089055415 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH4)) = q11EdgeS000G037082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F00AtanDown ^ 2) 3 2 q11EdgeS000G037082F00AtanH4 q11EdgeS000G037082F00AtanH3 q11EdgeS000G037082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91d041e30005303a : q11EdgeS000G037082F00AtanH2 = N3.frac (4743210066281746631130791120730488906112946153438602913843937214524291) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanH2_exact : hsum (-q11EdgeS000G037082F00AtanDown ^ 2) 2 4 = q11EdgeS000G037082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge8 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (-38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F00AtanH2 = N3.frac (4743210066281746631130791120730488906112946153438602913843937214524291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91d041e30005303a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F00AtanH3 = N3.frac (62773815414656044767123766925563954835089055415) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8cb84d60f397fd95
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38818191556083759561 : Int) * (62773815414656044767123766925563954835089055415 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-348109427353194546120706916993218489438252985707568566059637867545 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH3) = N3.frac (-348109427353194546120706916993218489438252985707568566059637867545) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-348109427353194546120706916993218489438252985707568566059637867545 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4743210066281746631130791120730488906112946153438602913843937214524291 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH3)) = N3.frac (4743210066281746631130791120730488906112946153438602913843937214524291) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4743210066281746631130791120730488906112946153438602913843937214524291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4743210066281746631130791120730488906112946153438602913843937214524291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH3)) = q11EdgeS000G037082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F00AtanDown ^ 2) 2 3 q11EdgeS000G037082F00AtanH3 q11EdgeS000G037082F00AtanH2 q11EdgeS000G037082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14a0d3b248cef075 : q11EdgeS000G037082F00AtanH1 = N3.frac (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanH1_exact : hsum (-q11EdgeS000G037082F00AtanDown ^ 2) 1 5 = q11EdgeS000G037082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge8 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (-38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F00AtanH1 = N3.frac (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_14a0d3b248cef075
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F00AtanH2 = N3.frac (4743210066281746631130791120730488906112946153438602913843937214524291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91d041e30005303a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-38818191556083759561 : Int) * (4743210066281746631130791120730488906112946153438602913843937214524291 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-184122836943669586586375262614476785004880326905784446580842375103157882456686913437996251 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH2) = N3.frac (-184122836943669586586375262614476785004880326905784446580842375103157882456686913437996251) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-184122836943669586586375262614476785004880326905784446580842375103157882456686913437996251 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH2)) = N3.frac (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH2)) = q11EdgeS000G037082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F00AtanDown ^ 2) 1 4 q11EdgeS000G037082F00AtanH2 q11EdgeS000G037082F00AtanH1 q11EdgeS000G037082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_81536662e72d0f78 : q11EdgeS000G037082F00AtanH0 = N3.frac (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanH0_exact : hsum (-q11EdgeS000G037082F00AtanDown ^ 2) 0 6 = q11EdgeS000G037082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge8 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (-38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F00AtanH0 = N3.frac (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81536662e72d0f78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F00AtanH1 = N3.frac (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_14a0d3b248cef075
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-38818191556083759561 : Int) * (1792039290663516747156473080012409351370277545445306547220061068306546070144366240701075702127 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-23187908153668285285338239295578998414022434041934824688927982087149027988359189539338509221122475024216641428749 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH1) = N3.frac (-23187908153668285285338239295578998414022434041934824688927982087149027988359189539338509221122475024216641428749) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-23187908153668285285338239295578998414022434041934824688927982087149027988359189539338509221122475024216641428749 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH1)) = N3.frac (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F00AtanDown ^ 2)) * q11EdgeS000G037082F00AtanH1)) = q11EdgeS000G037082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F00AtanDown ^ 2) 0 5 q11EdgeS000G037082F00AtanH1 q11EdgeS000G037082F00AtanH0 q11EdgeS000G037082F00AtanH1_exact hBridge33
theorem q11EdgeS000G037082F00AtanP0_exact : (q11EdgeS000G037082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_27359efe8693c7be : q11EdgeS000G037082F00AtanP1 = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanP1_exact : (q11EdgeS000G037082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G037082F00AtanP1 = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_27359efe8693c7be
  have hBridge2 : q11EdgeS000G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge10 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38818191556083759561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00AtanP0 * (q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38818191556083759561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (38818191556083759561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F00AtanP0 * (q11EdgeS000G037082F00AtanDown ^ 2)) = q11EdgeS000G037082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00AtanDown ^ 2) 0 q11EdgeS000G037082F00AtanP0 q11EdgeS000G037082F00AtanP1 q11EdgeS000G037082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21561a67e17360f8 : q11EdgeS000G037082F00AtanP2 = N3.frac (1506851995684812490503095949496058912721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanP2_exact : (q11EdgeS000G037082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G037082F00AtanP2 = N3.frac (1506851995684812490503095949496058912721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21561a67e17360f8
  have hBridge2 : q11EdgeS000G037082F00AtanP1 = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_27359efe8693c7be
  have hBridge3 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge10 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38818191556083759561 : Int) * (38818191556083759561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1506851995684812490503095949496058912721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00AtanP1 * (q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (1506851995684812490503095949496058912721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1506851995684812490503095949496058912721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1506851995684812490503095949496058912721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F00AtanP1 * (q11EdgeS000G037082F00AtanDown ^ 2)) = q11EdgeS000G037082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00AtanDown ^ 2) 1 q11EdgeS000G037082F00AtanP1 q11EdgeS000G037082F00AtanP2 q11EdgeS000G037082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9aaf08a431bdfd3d : q11EdgeS000G037082F00AtanP3 = N3.frac (58493269415160149917941143167157572526935531249635648275481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanP3_exact : (q11EdgeS000G037082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G037082F00AtanP3 = N3.frac (58493269415160149917941143167157572526935531249635648275481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9aaf08a431bdfd3d
  have hBridge2 : q11EdgeS000G037082F00AtanP2 = N3.frac (1506851995684812490503095949496058912721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21561a67e17360f8
  have hBridge3 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge10 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1506851995684812490503095949496058912721 : Int) * (38818191556083759561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (58493269415160149917941143167157572526935531249635648275481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00AtanP2 * (q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (58493269415160149917941143167157572526935531249635648275481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58493269415160149917941143167157572526935531249635648275481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (58493269415160149917941143167157572526935531249635648275481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F00AtanP2 * (q11EdgeS000G037082F00AtanDown ^ 2)) = q11EdgeS000G037082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00AtanDown ^ 2) 2 q11EdgeS000G037082F00AtanP2 q11EdgeS000G037082F00AtanP3 q11EdgeS000G037082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_15f228f32dd30c8c : q11EdgeS000G037082F00AtanP4 = N3.frac (2270602936899302160499985517498164114562065689603662430736633779347940695623841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanP4_exact : (q11EdgeS000G037082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G037082F00AtanP4 = N3.frac (2270602936899302160499985517498164114562065689603662430736633779347940695623841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_15f228f32dd30c8c
  have hBridge2 : q11EdgeS000G037082F00AtanP3 = N3.frac (58493269415160149917941143167157572526935531249635648275481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9aaf08a431bdfd3d
  have hBridge3 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge10 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58493269415160149917941143167157572526935531249635648275481 : Int) * (38818191556083759561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2270602936899302160499985517498164114562065689603662430736633779347940695623841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00AtanP3 * (q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (2270602936899302160499985517498164114562065689603662430736633779347940695623841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2270602936899302160499985517498164114562065689603662430736633779347940695623841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2270602936899302160499985517498164114562065689603662430736633779347940695623841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F00AtanP3 * (q11EdgeS000G037082F00AtanDown ^ 2)) = q11EdgeS000G037082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00AtanDown ^ 2) 3 q11EdgeS000G037082F00AtanP3 q11EdgeS000G037082F00AtanP4 q11EdgeS000G037082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be1a44794be73b7c : q11EdgeS000G037082F00AtanP5 = N3.frac (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanP5_exact : (q11EdgeS000G037082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G037082F00AtanP5 = N3.frac (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be1a44794be73b7c
  have hBridge2 : q11EdgeS000G037082F00AtanP4 = N3.frac (2270602936899302160499985517498164114562065689603662430736633779347940695623841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_15f228f32dd30c8c
  have hBridge3 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge10 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2270602936899302160499985517498164114562065689603662430736633779347940695623841 : Int) * (38818191556083759561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00AtanP4 * (q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F00AtanP4 * (q11EdgeS000G037082F00AtanDown ^ 2)) = q11EdgeS000G037082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00AtanDown ^ 2) 4 q11EdgeS000G037082F00AtanP4 q11EdgeS000G037082F00AtanP5 q11EdgeS000G037082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b37b7c3a53abc6db : q11EdgeS000G037082F00AtanP6 = N3.frac (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanP6_exact : (q11EdgeS000G037082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G037082F00AtanP6 = N3.frac (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b37b7c3a53abc6db
  have hBridge2 : q11EdgeS000G037082F00AtanP5 = N3.frac (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be1a44794be73b7c
  have hBridge3 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230424669 : Int) * (6230424669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (38818191556083759561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F00AtanDown ^ 2) = (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanDown) := pow_two q11EdgeS000G037082F00AtanDown
  have hBridge10 : (q11EdgeS000G037082F00AtanDown ^ 2) = N3.frac (38818191556083759561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88140699752363476654213090803639354804847399034631878284909597262539292048830105237406083543293801 : Int) * (38818191556083759561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F00AtanP5 * (q11EdgeS000G037082F00AtanDown ^ 2)) = N3.frac (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F00AtanP5 * (q11EdgeS000G037082F00AtanDown ^ 2)) = q11EdgeS000G037082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F00AtanDown ^ 2) 5 q11EdgeS000G037082F00AtanP5 q11EdgeS000G037082F00AtanP6 q11EdgeS000G037082F00AtanP5_exact hBridge19
def q11EdgeS000G037082F00AtanSeries : QI := ⟨((828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Rat) / (715 * 2 ^ 494)), ((828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G037082F00AtanShifted : QI := ⟨((828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Rat) / (715 * 2 ^ 494)), ((828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G037082F00AtanPositive : QI := ⟨((1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001 : Rat) / (13637542724609375 * 2 ^ 494)), ((1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS000G037082F00AtanValue : QI := ⟨((106386962129 : Rat) / 68719476736), ((851095697033 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_011f33dd50fa4237 : q11EdgeS000G037082F00AtanSeries.lo = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5feb0668009664d2 : q11EdgeS000G037082F00AtanSeries.hi = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanSeries_exact : atser q11EdgeS000G037082F00AtanRatio = q11EdgeS000G037082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082F00AtanRatio q11EdgeS000G037082F00AtanDown q11EdgeS000G037082F00AtanUp q11EdgeS000G037082F00AtanH0 q11EdgeS000G037082F00AtanP6 q11EdgeS000G037082F00AtanSeries
    q11EdgeS000G037082F00AtanDown_exact q11EdgeS000G037082F00AtanUp_exact q11EdgeS000G037082F00AtanH0_exact q11EdgeS000G037082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F00AtanDown = N3.frac (6230424669) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G037082F00AtanUp = N3.frac (24921698677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082F00AtanH0 = N3.frac (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81536662e72d0f78
  have hBridge7 : q11EdgeS000G037082F00AtanP6 = N3.frac (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b37b7c3a53abc6db
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6230424669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6230424669 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (6230424669 : Int) * (135421208391952354006923862104948093456547581308183038096383330595007519561533302287197201741945775040248567075250931 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (843731637471009767477359427263422868436191530154786892123073502619517298116677150035187568600788728871089140197544579867616839 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanH0) = N3.frac (843731637471009767477359427263422868436191530154786892123073502619517298116677150035187568600788728871089140197544579867616839) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6230424669 : Int) * (3421462566874509826818868506775485094040981302635486988022830080601812922519511823652529007721586920741659969265781361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (21317164780715008252295196139281175974354714804907892845005948069376793598588552099921894413946666634816586048523306009134794509 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanP6) = N3.frac (21317164780715008252295196139281175974354714804907892845005948069376793598588552099921894413946666634816586048523306009134794509) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21317164780715008252295196139281175974354714804907892845005948069376793598588552099921894413946666634816586048523306009134794509 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (21317164780715008252295196139281175974354714804907892845005948069376793598588552099921894413946666634816586048523306009134794509 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanP6) / (13 : Rat)) = N3.frac (21317164780715008252295196139281175974354714804907892845005948069376793598588552099921894413946666634816586048523306009134794509) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((843731637471009767477359427263422868436191530154786892123073502619517298116677150035187568600788728871089140197544579867616839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (21317164780715008252295196139281175974354714804907892845005948069376793598588552099921894413946666634816586048523306009134794509 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanH0) - ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanP6) / (13 : Rat))) = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((843731637471009767477359427263422868436191530154786892123073502619517298116677150035187568600788728871089140197544579867616839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (21317164780715008252295196139281175974354714804907892845005948069376793598588552099921894413946666634816586048523306009134794509 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (828757281108602342183624057893936708333486802608959961980323285803165123842834080032655959317586476397390170886723686453755490278045703165722243302347 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanH0) + ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanP6) / (13 : Rat))) = N3.frac (828757281108602342183624057893936708333486802608959961980323285803165123842834080032655959317586476397390170886723686453755490278045703165722243302347) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24921698677 : Int) * 274877906944 - (6230424669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G037082F00AtanUp - q11EdgeS000G037082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((828757281108602342183624057893936708333486802608959961980323285803165123842834080032655959317586476397390170886723686453755490278045703165722243302347 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanH0) + ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F00AtanUp - q11EdgeS000G037082F00AtanDown)) = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082F00AtanSeries.lo = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_011f33dd50fa4237
  have hBridge52 : q11EdgeS000G037082F00AtanSeries.hi = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5feb0668009664d2
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanH0) - ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanP6) / (13 : Rat))) = q11EdgeS000G037082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanH0) + ((q11EdgeS000G037082F00AtanDown * q11EdgeS000G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F00AtanUp - q11EdgeS000G037082F00AtanDown)) = q11EdgeS000G037082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d0652da8273ac909 : q11EdgeS000G037082F00AtanShifted.lo = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_504a0659b3f66e6c : q11EdgeS000G037082F00AtanShifted.hi = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanShifted_exact : atanS q11EdgeS000G037082F00AtanReduced = q11EdgeS000G037082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082F00AtanReduced q11EdgeS000G037082F00AtanRatio q11EdgeS000G037082F00AtanIndex q11EdgeS000G037082F00AtanSeries q11EdgeS000G037082F00AtanShifted
    q11EdgeS000G037082F00AtanIndex_exact q11EdgeS000G037082F00AtanRatio_exact q11EdgeS000G037082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F00AtanSeries.lo = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_011f33dd50fa4237
  have hBridge5 : q11EdgeS000G037082F00AtanSeries.hi = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5feb0668009664d2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082F00AtanSeries.lo) = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082F00AtanSeries.hi) = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082F00AtanShifted.lo = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0652da8273ac909
  have hBridge17 : q11EdgeS000G037082F00AtanShifted.hi = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_504a0659b3f66e6c
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082F00AtanSeries.lo) = q11EdgeS000G037082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082F00AtanSeries.hi) = q11EdgeS000G037082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_482fa2e846810d5b : q11EdgeS000G037082F00AtanPositive.lo = N3.frac (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b92314a3450c9198 : q11EdgeS000G037082F00AtanPositive.hi = N3.frac (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F00AtanPositive_exact : atanP q11EdgeS000G037082F00AtanMagnitude = q11EdgeS000G037082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082F00AtanMagnitude q11EdgeS000G037082F00AtanReduced q11EdgeS000G037082F00AtanShifted q11EdgeS000G037082F00AtanPositive
    q11EdgeS000G037082F00AtanReduced_exact q11EdgeS000G037082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F00AtanMagnitude = N3.frac (3633361919327320404381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (3633361919327320404381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3551007582502320404380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082F00AtanShifted.lo = N3.frac (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0652da8273ac909
  have hBridge24 : q11EdgeS000G037082F00AtanShifted.hi = N3.frac (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_504a0659b3f66e6c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (828757281141862482207391029205473765782441890100982590645374960241646115357340133856725048288992978878051991646784179442458230580284246536247649960907 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F00AtanShifted.hi) = N3.frac (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (828757281108602342181279169768058057425734331033639032623144267174625255629883425745024512021741735666398762501189553123925665812708139504717415906357 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F00AtanShifted.lo) = N3.frac (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082F00AtanPositive.lo = N3.frac (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_482fa2e846810d5b
  have hBridge46 : q11EdgeS000G037082F00AtanPositive.hi = N3.frac (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b92314a3450c9198
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F00AtanShifted.hi) = q11EdgeS000G037082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F00AtanShifted.lo) = q11EdgeS000G037082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082F00AtanValue_exact : atanI q11EdgeS000G037082F00AtanArgument = q11EdgeS000G037082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082F00AtanArgument q11EdgeS000G037082F00AtanMagnitude q11EdgeS000G037082F00AtanPositive q11EdgeS000G037082F00AtanValue
    q11EdgeS000G037082F00AtanMagnitude_exact q11EdgeS000G037082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F00AtanArgument = N3.frac (3633361919327320404381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (3633361919327320404381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633361919327320404381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F00AtanPositive.lo = N3.frac (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_482fa2e846810d5b
  have hBridge10 : q11EdgeS000G037082F00AtanPositive.hi = N3.frac (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b92314a3450c9198
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1702191394064 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 622987493891930193212547432103137939598493532549076565127894586703047646139580828836372070191660246606907791498660439634791873433390478865627298200815634576127819776 rfl
  have hInt13 : (1079847795750607478105215258299819601649611348379377825739817351703756642742413476849244436017566511669000286098788168376354473776749272535892172442276195956765892001 : Int) * 1099511627776 < ((1702191394064 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 74528197819299320986778198928772656842208864952627926392198296463246351752960551909258824711588740699116038423778852668409783632450497382496912999184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS000G037082F00AtanPositive.lo) = N3.frac (1702191394064) 1099511627776 := root129_rdn_cert (1702191394064 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1702191394066 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 622987497775739129405756847666258201776639901440842122566115509757245124450153991031160402691797236668038959627202311447442907045600047181396222005495658191867871231 rfl
  have hInt17 : (1079847795751241864934762404389857219488031750473047196952120173480293730792349770200922244970866865881300317655091420193044592101768422943169484325142441548455731807 : Int) * 1099511627776 ≤ (1702191394066 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74528193935490384793568783365652394664062496060862368953977373409048873442387389714470492211451750637984870295236980855758750020240929066727989194504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS000G037082F00AtanPositive.hi) = N3.frac (1702191394066) 1099511627776 := root129_rup_cert (1702191394066 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082F00AtanValue.lo = N3.frac (106386962129) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G037082F00AtanValue.hi = N3.frac (851095697033) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702191394064 : Int) * 68719476736 = (106386962129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082F00AtanPositive.lo) = q11EdgeS000G037082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702191394066 : Int) * 549755813888 = (851095697033 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082F00AtanPositive.hi) = q11EdgeS000G037082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082F00 : EV := ⟨⟨((324229681263 : Rat) / 1099511627776), ((324229681267 : Rat) / 1099511627776)⟩, ⟨((2345135714015 : Rat) / 2199023255552), ((2345135714017 : Rat) / 2199023255552)⟩, ⟨((106386962129 : Rat) / 68719476736), ((851095697033 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G037082F00AtU_exact : edge q11EdgeS000G037082F00U q11EdgeS000G037082Y = q11EdgeS000G037082F00 := by
  refine q11Edge082_exact q11EdgeS000G037082F00U q11EdgeS000G037082Y q11EdgeS000G037082F00LogArgument q11EdgeS000G037082F00AtanArgument q11EdgeS000G037082F00LogValue q11EdgeS000G037082F00AtanValue q11EdgeS000G037082F00
    q11EdgeS000G037082F00LogArgument_exact q11EdgeS000G037082F00AtanArgument_exact q11EdgeS000G037082F00LogValue_exact q11EdgeS000G037082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F00U = N3.frac (3633361919327320404381) (1251034646447456845000) := rfl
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
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (3633361919327320404381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633361919327320404381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082F00LogValue.lo = N3.frac (2345135714015) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082F00LogValue.hi = N3.frac (2345135714017) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345135714015 : Int) * (2199023255552 : Int) = (2345135714015 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.lo) = N3.frac (2345135714015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345135714017 : Int) * (2199023255552 : Int) = (2345135714017 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.hi) = N3.frac (2345135714017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082F00AtanValue.lo = N3.frac (106386962129) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G037082F00AtanValue.hi = N3.frac (851095697033) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345135714015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146112458463 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.lo) - (1 : Rat)) = N3.frac (146112458463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633361919327320404381 : Int) * (146112458463 : Int) * (2751054281039231862602926653440000 : Int) = (530879442518759059486211225726403 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.lo) - (1 : Rat))) = N3.frac (530879442518759059486211225726403) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268657644632737486582317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (106386962129 : Int) * (268657644632737486582317056 : Int) = (27379461603000578438828125 : Int) * 250206929289491369 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.lo) = N3.frac (27379461603000578438828125) (268657644632737486582317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268657644632737486582317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((530879442518759059486211225726403 : Int) * 268657644632737486582317056 + (27379461603000578438828125 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (811245129333484982699811225726403 : Int) * 2751054281039231862602926653440000 * 268657644632737486582317056 := rfl
  have hBridge57 : ((q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.lo)) = N3.frac (811245129333484982699811225726403) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345135714017 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146112458465 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.hi) - (1 : Rat)) = N3.frac (146112458465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633361919327320404381 : Int) * (146112458465 : Int) * (550210856207846372520585330688000 : Int) = (106175888505205156664973173307033 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.hi) - (1 : Rat))) = N3.frac (106175888505205156664973173307033) (550210856207846372520585330688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (851095697033 : Int) * (2149261157061899892658536448 : Int) = (219035692824261984813203125 : Int) * 250206929289491369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.hi) = N3.frac (219035692824261984813203125) (2149261157061899892658536448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((106175888505205156664973173307033 : Int) * 2149261157061899892658536448 + (219035692824261984813203125 : Int) * 550210856207846372520585330688000) * (550210856207846372520585330688000 : Int) = (162249025868216224777153173307033 : Int) * 550210856207846372520585330688000 * 2149261157061899892658536448 := rfl
  have hBridge77 : ((q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.hi)) = N3.frac (162249025868216224777153173307033) (550210856207846372520585330688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (324229681263 : Int) * 2751054281039231862602926653440000 ≤ (811245129333484982699811225726403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249948061019921590536668056649728 rfl
  have hInt80 : (811245129333484982699811225726403 : Int) * 1099511627776 < ((324229681263 : Int)+1) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501106220019310272066258596790271 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.lo))) = N3.frac (324229681263) 1099511627776 := root129_rdn_cert (324229681263 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550210856207846372520585330688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((324229681267 : Int)-1) * 550210856207846372520585330688000 < (162249025868216224777153173307033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69766155617505645374238367940607 rfl
  have hInt84 : (162249025868216224777153173307033 : Int) * 1099511627776 ≤ (324229681267 : Int) * 550210856207846372520585330688000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480444700590340727146346962747392 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.hi))) = N3.frac (324229681267) 1099511627776 := root129_rup_cert (324229681267 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082F00.g.lo = N3.frac (324229681263) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (324229681263 : Int) * 1099511627776 = (324229681263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.lo))) = q11EdgeS000G037082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082F00.g.hi = N3.frac (324229681267) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (324229681267 : Int) * 1099511627776 = (324229681267 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F00AtanValue.hi))) = q11EdgeS000G037082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082F00.l.lo = N3.frac (2345135714015) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345135714015 : Int) * 2199023255552 = (2345135714015 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.lo) = q11EdgeS000G037082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082F00.l.hi = N3.frac (2345135714017) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345135714017 : Int) * 2199023255552 = (2345135714017 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F00LogValue.hi) = q11EdgeS000G037082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082F00.a.lo = N3.frac (106386962129) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106386962129 : Int) * 68719476736 = (106386962129 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G037082F00AtanValue.lo = q11EdgeS000G037082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082F00.a.hi = N3.frac (851095697033) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851095697033 : Int) * 549755813888 = (851095697033 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G037082F00AtanValue.hi = q11EdgeS000G037082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082F00_exact : edge (q11EdgeS000G037082X + frequencyEdge 0) q11EdgeS000G037082Y = q11EdgeS000G037082F00 := by
  rw [q11EdgeS000G037082F00U_exact]
  exact q11EdgeS000G037082F00AtU_exact

end Li2Lean.P0.Q11Data
end
