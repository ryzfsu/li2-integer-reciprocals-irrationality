/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082P00U : Rat := ((10259349220026018102399 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082P00LogArgument : Rat := ((139497536714070136027209298499212444849555201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082P00AtanArgument : Rat := ((10259349220026018102399 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082P00U_exact : q11EdgeS004G030082X - pinnedEdge 0 = q11EdgeS004G030082P00U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (8 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (10259349220026018102399 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 0) = N3.frac (10259349220026018102399) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P00U = N3.frac (10259349220026018102399) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10259349220026018102399 : Int) * 6305973962953478005000 = (10259349220026018102399 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 0) = q11EdgeS004G030082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P00LogArgument_exact : q11EdgeS004G030082P00U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P00LogArgument := by
  have hBridge1 : q11EdgeS004G030082P00U = N3.frac (10259349220026018102399) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10259349220026018102399 : Int) * (10259349220026018102399 : Int) * (39765307621447192390648531926018780025000000 : Int) = (105254246418448465997106798499212444849555201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082P00U * q11EdgeS004G030082P00U) = N3.frac (105254246418448465997106798499212444849555201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00U ^ 2) = (q11EdgeS004G030082P00U * q11EdgeS004G030082P00U) := pow_two q11EdgeS004G030082P00U
  have hBridge8 : (q11EdgeS004G030082P00U ^ 2) = N3.frac (105254246418448465997106798499212444849555201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((105254246418448465997106798499212444849555201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (139497536714070136027209298499212444849555201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P00U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (139497536714070136027209298499212444849555201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P00LogArgument = N3.frac (139497536714070136027209298499212444849555201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139497536714070136027209298499212444849555201 : Int) * 39765307621447192390648531926018780025000000 = (139497536714070136027209298499212444849555201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082P00U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P00AtanArgument_exact : q11EdgeS004G030082P00U / q11EdgeS004G030082Y = q11EdgeS004G030082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P00U = N3.frac (10259349220026018102399) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10259349220026018102399 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (10259349220026018102399 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P00U / q11EdgeS004G030082Y) = N3.frac (10259349220026018102399) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P00AtanArgument = N3.frac (10259349220026018102399) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10259349220026018102399 : Int) * 5851776678550000000000 = (10259349220026018102399 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P00U / q11EdgeS004G030082Y) = q11EdgeS004G030082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P00LogK : Int := 2
def q11EdgeS004G030082P00LogDown : Rat := ((482138743661 : Rat) / 549755813888)
def q11EdgeS004G030082P00LogUp : Rat := ((964277487323 : Rat) / 1099511627776)
def q11EdgeS004G030082P00LogY : Rat := ((-67617070227 : Rat) / 1031894557549)
theorem q11EdgeS004G030082P00LogK_exact : logRed q11EdgeS004G030082P00LogArgument = q11EdgeS004G030082P00LogK := by
  have hBridge1 : q11EdgeS004G030082P00LogArgument = N3.frac (139497536714070136027209298499212444849555201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2230239944948406687223938549667846360515199 : Int) * 139497536714070136027209298499212444849555201 + (7823728702499188165755507651511388897009774 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P00LogArgument.num = (139497536714070136027209298499212444849555201 : Int) ∧ q11EdgeS004G030082P00LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (-2230239944948406687223938549667846360515199) (7823728702499188165755507651511388897009774) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 139497536714070136027209298499212444849555201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (139497536714070136027209298499212444849555201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 139497536714070136027209298499212444849555201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139497536714070136027209298499212444849555201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (139497536714070136027209298499212444849555201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P00LogArgument / pow2z (2 : Int)) = N3.frac (139497536714070136027209298499212444849555201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (159061230485788769562594127704075120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159061230485788769562594127704075120099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (139497536714070136027209298499212444849555201 : Int) * 3 ≤ (4 : Int) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217752311800944670168748615318663145851334397 rfl
  have hBridge42 : (q11EdgeS004G030082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (159061230485788769562594127704075120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159061230485788769562594127704075120099999999 rfl
  have hInt45 : (2 : Int) * 159061230485788769562594127704075120100000000 ≤ (139497536714070136027209298499212444849555201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100370149170632868956439640089487094348665603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 139497536714070136027209298499212444849555201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G030082P00LogDown_exact : rdn (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK) = q11EdgeS004G030082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogArgument = N3.frac (139497536714070136027209298499212444849555201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139497536714070136027209298499212444849555201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (139497536714070136027209298499212444849555201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK) = N3.frac (139497536714070136027209298499212444849555201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159061230485788769562594127704075120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (964277487322 : Int) * 159061230485788769562594127704075120100000000 ≤ (139497536714070136027209298499212444849555201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47677402442299156914203500607689108876862976 rfl
  have hInt18 : (139497536714070136027209298499212444849555201 : Int) * 1099511627776 < ((964277487322 : Int)+1) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111383828043489612648390627096386011223137023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK)) = N3.frac (964277487322) 1099511627776 := root129_rdn_cert (964277487322 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P00LogDown = N3.frac (482138743661) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (964277487322 : Int) * 549755813888 = (482138743661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK)) = q11EdgeS004G030082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P00LogUp_exact : rup (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK) = q11EdgeS004G030082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogArgument = N3.frac (139497536714070136027209298499212444849555201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139497536714070136027209298499212444849555201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (139497536714070136027209298499212444849555201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK) = N3.frac (139497536714070136027209298499212444849555201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159061230485788769562594127704075120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((964277487323 : Int)-1) * 159061230485788769562594127704075120100000000 < (139497536714070136027209298499212444849555201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47677402442299156914203500607689108876862975 rfl
  have hInt18 : (139497536714070136027209298499212444849555201 : Int) * 1099511627776 ≤ (964277487323 : Int) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111383828043489612648390627096386011223137024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK)) = N3.frac (964277487323) 1099511627776 := root129_rup_cert (964277487323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P00LogUp = N3.frac (964277487323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (964277487323 : Int) * 1099511627776 = (964277487323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P00LogArgument / pow2z q11EdgeS004G030082P00LogK)) = q11EdgeS004G030082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P00LogY_exact : logCoordinate q11EdgeS004G030082P00LogDown = q11EdgeS004G030082P00LogY := by
  have hBridge1 : q11EdgeS004G030082P00LogDown = N3.frac (482138743661) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((482138743661 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67617070227 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P00LogDown - (1 : Rat)) = N3.frac (-67617070227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((482138743661 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1031894557549 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P00LogDown + (1 : Rat)) = N3.frac (1031894557549) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-67617070227 : Int) * 549755813888 * (1031894557549 : Int) = (-67617070227 : Int) * 549755813888 * (1031894557549 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P00LogDown - (1 : Rat)) / (q11EdgeS004G030082P00LogDown + (1 : Rat))) = N3.frac (-67617070227) (1031894557549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P00LogDown = ((q11EdgeS004G030082P00LogDown - (1 : Rat)) / (q11EdgeS004G030082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P00LogDown = N3.frac (-67617070227) (1031894557549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt23 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-67617070227 : Int) * 1031894557549 = (-67617070227 : Int) * 1031894557549 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P00LogDown = q11EdgeS004G030082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P00LogH0 : Rat := ((75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596 : Rat) / 75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055)
def q11EdgeS004G030082P00LogH1 : Rat := ((70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487 : Rat) / 212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165)
def q11EdgeS004G030082P00LogH2 : Rat := ((13321066926971105249313975171211180630417821424139961340174589389676075936 : Rat) / 66401000142953816124830706965367108435615092651224289552020923665341821055)
def q11EdgeS004G030082P00LogH3 : Rat := ((12513736760670342801662530417493158882744494260135 : Rat) / 87303571925948292334355981777484462077523889179677)
def q11EdgeS004G030082P00LogH4 : Rat := ((11754018770566458650245172 : Rat) / 105415831412025400815852699)
def q11EdgeS004G030082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P00LogP1 : Rat := ((4572068186083049831529 : Rat) / 1064806377899246472887401)
def q11EdgeS004G030082P00LogP2 : Rat := ((20903807498192749581179698547304995282477841 : Rat) / 1133812622414912887459168594512785221786024534801)
def q11EdgeS004G030082P00LogP3 : Rat := ((95573633230491380547016078901889844243325705981256350460725648889 : Rat) / 1207290911690069384087831035733947426102092593658623446400380430278942201)
def q11EdgeS004G030082P00LogP4 : Rat := ((436969167921499420284638236758112685357860826037016322616368509297127792025320656021281 : Rat) / 1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601)
def q11EdgeS004G030082P00LogP5 : Rat := ((1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649 : Rat) / 1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001)
def q11EdgeS004G030082P00LogP6 : Rat := ((9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321 : Rat) / 1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401)
theorem q11EdgeS004G030082P00LogH6_exact : hsum (q11EdgeS004G030082P00LogY ^ 2) 6 0 = q11EdgeS004G030082P00LogH6 := by
  have hBridge1 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt2 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge6 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge8 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P00LogH5_exact : hsum (q11EdgeS004G030082P00LogY ^ 2) 5 1 = q11EdgeS004G030082P00LogH5 := by
  have hBridge1 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt2 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge6 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge8 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4572068186083049831529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1064806377899246472887401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH6)) = q11EdgeS004G030082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 5 0 q11EdgeS004G030082P00LogH6 q11EdgeS004G030082P00LogH5 q11EdgeS004G030082P00LogH6_exact hBridge32
theorem q11EdgeS004G030082P00LogH4_exact : hsum (q11EdgeS004G030082P00LogY ^ 2) 4 2 = q11EdgeS004G030082P00LogH4 := by
  have hBridge1 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt2 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge6 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge8 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogH4 = N3.frac (11754018770566458650245172) (105415831412025400815852699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11712870156891711201761411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4572068186083049831529 : Int) * (1 : Int) * (11712870156891711201761411 : Int) = (4572068186083049831529 : Int) * 1064806377899246472887401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH5) = N3.frac (4572068186083049831529) (11712870156891711201761411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11712870156891711201761411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105415831412025400815852699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11712870156891711201761411 + (4572068186083049831529 : Int) * 9) * (105415831412025400815852699 : Int) = (11754018770566458650245172 : Int) * 9 * 11712870156891711201761411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH5)) = N3.frac (11754018770566458650245172) (105415831412025400815852699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105415831412025400815852699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105415831412025400815852699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11754018770566458650245172 : Int) * 105415831412025400815852699 = (11754018770566458650245172 : Int) * 105415831412025400815852699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH5)) = q11EdgeS004G030082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 4 1 q11EdgeS004G030082P00LogH5 q11EdgeS004G030082P00LogH4 q11EdgeS004G030082P00LogH5_exact hBridge32
theorem q11EdgeS004G030082P00LogH3_exact : hsum (q11EdgeS004G030082P00LogY ^ 2) 3 3 = q11EdgeS004G030082P00LogH3 := by
  have hBridge1 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt2 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge6 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge8 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogH3 = N3.frac (12513736760670342801662530417493158882744494260135) (87303571925948292334355981777484462077523889179677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P00LogH4 = N3.frac (11754018770566458650245172) (105415831412025400815852699) := rfl
  have hInt19 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105415831412025400815852699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12471938846564041762050854539640637439646269882811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4572068186083049831529 : Int) * (11754018770566458650245172 : Int) * (12471938846564041762050854539640637439646269882811 : Int) = (5971130586614434230239411121788777585460625332 : Int) * 1064806377899246472887401 * 105415831412025400815852699 := rfl
  have hBridge23 : ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH4) = N3.frac (5971130586614434230239411121788777585460625332) (12471938846564041762050854539640637439646269882811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12471938846564041762050854539640637439646269882811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87303571925948292334355981777484462077523889179677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12471938846564041762050854539640637439646269882811 + (5971130586614434230239411121788777585460625332 : Int) * 7) * (87303571925948292334355981777484462077523889179677 : Int) = (12513736760670342801662530417493158882744494260135 : Int) * 7 * 12471938846564041762050854539640637439646269882811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH4)) = N3.frac (12513736760670342801662530417493158882744494260135) (87303571925948292334355981777484462077523889179677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87303571925948292334355981777484462077523889179677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87303571925948292334355981777484462077523889179677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12513736760670342801662530417493158882744494260135 : Int) * 87303571925948292334355981777484462077523889179677 = (12513736760670342801662530417493158882744494260135 : Int) * 87303571925948292334355981777484462077523889179677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH4)) = q11EdgeS004G030082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 3 2 q11EdgeS004G030082P00LogH4 q11EdgeS004G030082P00LogH3 q11EdgeS004G030082P00LogH4_exact hBridge32
theorem q11EdgeS004G030082P00LogH2_exact : hsum (q11EdgeS004G030082P00LogY ^ 2) 2 4 = q11EdgeS004G030082P00LogH2 := by
  have hBridge1 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt2 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge6 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge8 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogH2 = N3.frac (13321066926971105249313975171211180630417821424139961340174589389676075936) (66401000142953816124830706965367108435615092651224289552020923665341821055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P00LogH3 = N3.frac (12513736760670342801662530417493158882744494260135) (87303571925948292334355981777484462077523889179677) := rfl
  have hInt19 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87303571925948292334355981777484462077523889179677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13280200028590763224966141393073421687123018530244857910404184733068364211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4572068186083049831529 : Int) * (12513736760670342801662530417493158882744494260135 : Int) * (13280200028590763224966141393073421687123018530244857910404184733068364211 : Int) = (8173379676068404869566755627551788658960578779020685954080931321542345 : Int) * 1064806377899246472887401 * 87303571925948292334355981777484462077523889179677 := rfl
  have hBridge23 : ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH3) = N3.frac (8173379676068404869566755627551788658960578779020685954080931321542345) (13280200028590763224966141393073421687123018530244857910404184733068364211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13280200028590763224966141393073421687123018530244857910404184733068364211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66401000142953816124830706965367108435615092651224289552020923665341821055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13280200028590763224966141393073421687123018530244857910404184733068364211 + (8173379676068404869566755627551788658960578779020685954080931321542345 : Int) * 5) * (66401000142953816124830706965367108435615092651224289552020923665341821055 : Int) = (13321066926971105249313975171211180630417821424139961340174589389676075936 : Int) * 5 * 13280200028590763224966141393073421687123018530244857910404184733068364211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH3)) = N3.frac (13321066926971105249313975171211180630417821424139961340174589389676075936) (66401000142953816124830706965367108435615092651224289552020923665341821055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66401000142953816124830706965367108435615092651224289552020923665341821055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66401000142953816124830706965367108435615092651224289552020923665341821055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13321066926971105249313975171211180630417821424139961340174589389676075936 : Int) * 66401000142953816124830706965367108435615092651224289552020923665341821055 = (13321066926971105249313975171211180630417821424139961340174589389676075936 : Int) * 66401000142953816124830706965367108435615092651224289552020923665341821055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH3)) = q11EdgeS004G030082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 2 3 q11EdgeS004G030082P00LogH3 q11EdgeS004G030082P00LogH2 q11EdgeS004G030082P00LogH3_exact hBridge32
theorem q11EdgeS004G030082P00LogH1_exact : hsum (q11EdgeS004G030082P00LogY ^ 2) 1 5 = q11EdgeS004G030082P00LogH1 := by
  have hBridge1 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt2 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge6 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge8 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogH1 = N3.frac (70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487) (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P00LogH2 = N3.frac (13321066926971105249313975171211180630417821424139961340174589389676075936) (66401000142953816124830706965367108435615092651224289552020923665341821055) := rfl
  have hInt19 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66401000142953816124830706965367108435615092651224289552020923665341821055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70704208451106000200952193559189299427156537209811508981726190450436546793149728674312065306028055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4572068186083049831529 : Int) * (13321066926971105249313975171211180630417821424139961340174589389676075936 : Int) * (70704208451106000200952193559189299427156537209811508981726190450436546793149728674312065306028055 : Int) = (60904826301487688015717508242694995228627122702976917736836194477169216340565121134366610986144 : Int) * 1064806377899246472887401 * 66401000142953816124830706965367108435615092651224289552020923665341821055 := rfl
  have hBridge23 : ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH2) = N3.frac (60904826301487688015717508242694995228627122702976917736836194477169216340565121134366610986144) (70704208451106000200952193559189299427156537209811508981726190450436546793149728674312065306028055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70704208451106000200952193559189299427156537209811508981726190450436546793149728674312065306028055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70704208451106000200952193559189299427156537209811508981726190450436546793149728674312065306028055 + (60904826301487688015717508242694995228627122702976917736836194477169216340565121134366610986144 : Int) * 3) * (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 : Int) = (70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487 : Int) * 3 * 70704208451106000200952193559189299427156537209811508981726190450436546793149728674312065306028055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH2)) = N3.frac (70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487) (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487 : Int) * 212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 = (70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487 : Int) * 212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH2)) = q11EdgeS004G030082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 1 4 q11EdgeS004G030082P00LogH2 q11EdgeS004G030082P00LogH1 q11EdgeS004G030082P00LogH2_exact hBridge32
theorem q11EdgeS004G030082P00LogH0_exact : hsum (q11EdgeS004G030082P00LogY ^ 2) 0 6 = q11EdgeS004G030082P00LogH0 := by
  have hBridge1 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt2 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge6 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge8 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P00LogH0 = N3.frac (75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596) (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P00LogH1 = N3.frac (70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487) (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165) := rfl
  have hInt19 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4572068186083049831529 : Int) * (70886922930010463264999346083917384412842418577920439734936699033868054442171424037715165138986487 : Int) * (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) = (108033281712540630249323924524482599500284538827748765999385182218585719502336687862596835833655550301161274538385849541 : Int) * 1064806377899246472887401 * 212112625353318000602856580677567898281469611629434526945178571351309640379449186022936195918084165 := rfl
  have hBridge23 : ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH1) = N3.frac (108033281712540630249323924524482599500284538827748765999385182218585719502336687862596835833655550301161274538385849541) (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 + (108033281712540630249323924524482599500284538827748765999385182218585719502336687862596835833655550301161274538385849541 : Int) * 1) * (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) = (75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596 : Int) * 1 * 75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH1)) = N3.frac (75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596) (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596 : Int) * 75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 = (75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596 : Int) * 75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P00LogY ^ 2) * q11EdgeS004G030082P00LogH1)) = q11EdgeS004G030082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 0 5 q11EdgeS004G030082P00LogH1 q11EdgeS004G030082P00LogH0 q11EdgeS004G030082P00LogH1_exact hBridge32
theorem q11EdgeS004G030082P00LogP0_exact : (q11EdgeS004G030082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P00LogP0 := by
  have hBridge1 : q11EdgeS004G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P00LogP1_exact : (q11EdgeS004G030082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P00LogP1 := by
  have hBridge1 : q11EdgeS004G030082P00LogP1 = N3.frac (4572068186083049831529) (1064806377899246472887401) := rfl
  have hBridge2 : q11EdgeS004G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt4 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge8 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge10 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4572068186083049831529 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1 * 1064806377899246472887401 := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogP0 * (q11EdgeS004G030082P00LogY ^ 2)) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4572068186083049831529 : Int) * 1064806377899246472887401 = (4572068186083049831529 : Int) * 1064806377899246472887401 := rfl
  have hBridge19 : (q11EdgeS004G030082P00LogP0 * (q11EdgeS004G030082P00LogY ^ 2)) = q11EdgeS004G030082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 0 q11EdgeS004G030082P00LogP0 q11EdgeS004G030082P00LogP1 q11EdgeS004G030082P00LogP0_exact hBridge19
theorem q11EdgeS004G030082P00LogP2_exact : (q11EdgeS004G030082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P00LogP2 := by
  have hBridge1 : q11EdgeS004G030082P00LogP2 = N3.frac (20903807498192749581179698547304995282477841) (1133812622414912887459168594512785221786024534801) := rfl
  have hBridge2 : q11EdgeS004G030082P00LogP1 = N3.frac (4572068186083049831529) (1064806377899246472887401) := rfl
  have hBridge3 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt4 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge8 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge10 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge9.trans hBridge8
  have hInt11 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1133812622414912887459168594512785221786024534801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4572068186083049831529 : Int) * (4572068186083049831529 : Int) * (1133812622414912887459168594512785221786024534801 : Int) = (20903807498192749581179698547304995282477841 : Int) * 1064806377899246472887401 * 1064806377899246472887401 := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogP1 * (q11EdgeS004G030082P00LogY ^ 2)) = N3.frac (20903807498192749581179698547304995282477841) (1133812622414912887459168594512785221786024534801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1133812622414912887459168594512785221786024534801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1133812622414912887459168594512785221786024534801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20903807498192749581179698547304995282477841 : Int) * 1133812622414912887459168594512785221786024534801 = (20903807498192749581179698547304995282477841 : Int) * 1133812622414912887459168594512785221786024534801 := rfl
  have hBridge19 : (q11EdgeS004G030082P00LogP1 * (q11EdgeS004G030082P00LogY ^ 2)) = q11EdgeS004G030082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 1 q11EdgeS004G030082P00LogP1 q11EdgeS004G030082P00LogP2 q11EdgeS004G030082P00LogP1_exact hBridge19
theorem q11EdgeS004G030082P00LogP3_exact : (q11EdgeS004G030082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P00LogP3 := by
  have hBridge1 : q11EdgeS004G030082P00LogP3 = N3.frac (95573633230491380547016078901889844243325705981256350460725648889) (1207290911690069384087831035733947426102092593658623446400380430278942201) := rfl
  have hBridge2 : q11EdgeS004G030082P00LogP2 = N3.frac (20903807498192749581179698547304995282477841) (1133812622414912887459168594512785221786024534801) := rfl
  have hBridge3 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt4 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge8 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge10 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge9.trans hBridge8
  have hInt11 : (1133812622414912887459168594512785221786024534801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1207290911690069384087831035733947426102092593658623446400380430278942201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20903807498192749581179698547304995282477841 : Int) * (4572068186083049831529 : Int) * (1207290911690069384087831035733947426102092593658623446400380430278942201 : Int) = (95573633230491380547016078901889844243325705981256350460725648889 : Int) * 1133812622414912887459168594512785221786024534801 * 1064806377899246472887401 := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogP2 * (q11EdgeS004G030082P00LogY ^ 2)) = N3.frac (95573633230491380547016078901889844243325705981256350460725648889) (1207290911690069384087831035733947426102092593658623446400380430278942201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1207290911690069384087831035733947426102092593658623446400380430278942201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1207290911690069384087831035733947426102092593658623446400380430278942201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95573633230491380547016078901889844243325705981256350460725648889 : Int) * 1207290911690069384087831035733947426102092593658623446400380430278942201 = (95573633230491380547016078901889844243325705981256350460725648889 : Int) * 1207290911690069384087831035733947426102092593658623446400380430278942201 := rfl
  have hBridge19 : (q11EdgeS004G030082P00LogP2 * (q11EdgeS004G030082P00LogY ^ 2)) = q11EdgeS004G030082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 2 q11EdgeS004G030082P00LogP2 q11EdgeS004G030082P00LogP3 q11EdgeS004G030082P00LogP2_exact hBridge19
theorem q11EdgeS004G030082P00LogP4_exact : (q11EdgeS004G030082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P00LogP4 := by
  have hBridge1 : q11EdgeS004G030082P00LogP4 = N3.frac (436969167921499420284638236758112685357860826037016322616368509297127792025320656021281) (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601) := rfl
  have hBridge2 : q11EdgeS004G030082P00LogP3 = N3.frac (95573633230491380547016078901889844243325705981256350460725648889) (1207290911690069384087831035733947426102092593658623446400380430278942201) := rfl
  have hBridge3 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt4 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge8 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge10 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge9.trans hBridge8
  have hInt11 : (1207290911690069384087831035733947426102092593658623446400380430278942201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95573633230491380547016078901889844243325705981256350460725648889 : Int) * (4572068186083049831529 : Int) * (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 : Int) = (436969167921499420284638236758112685357860826037016322616368509297127792025320656021281 : Int) * 1207290911690069384087831035733947426102092593658623446400380430278942201 * 1064806377899246472887401 := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogP3 * (q11EdgeS004G030082P00LogY ^ 2)) = N3.frac (436969167921499420284638236758112685357860826037016322616368509297127792025320656021281) (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436969167921499420284638236758112685357860826037016322616368509297127792025320656021281 : Int) * 1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 = (436969167921499420284638236758112685357860826037016322616368509297127792025320656021281 : Int) * 1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 := rfl
  have hBridge19 : (q11EdgeS004G030082P00LogP3 * (q11EdgeS004G030082P00LogY ^ 2)) = q11EdgeS004G030082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 3 q11EdgeS004G030082P00LogP3 q11EdgeS004G030082P00LogP4 q11EdgeS004G030082P00LogP3_exact hBridge19
theorem q11EdgeS004G030082P00LogP5_exact : (q11EdgeS004G030082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P00LogP5 := by
  have hBridge1 : q11EdgeS004G030082P00LogP5 = N3.frac (1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649) (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001) := rfl
  have hBridge2 : q11EdgeS004G030082P00LogP4 = N3.frac (436969167921499420284638236758112685357860826037016322616368509297127792025320656021281) (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601) := rfl
  have hBridge3 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt4 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge8 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge10 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge9.trans hBridge8
  have hInt11 : (1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436969167921499420284638236758112685357860826037016322616368509297127792025320656021281 : Int) * (4572068186083049831529 : Int) * (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 : Int) = (1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649 : Int) * 1285531062747381821835494428348896353221027949269300163304112553644300850784540521351128460109601 * 1064806377899246472887401 := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogP4 * (q11EdgeS004G030082P00LogY ^ 2)) = N3.frac (1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649) (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649 : Int) * 1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 = (1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649 : Int) * 1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 := rfl
  have hBridge19 : (q11EdgeS004G030082P00LogP4 * (q11EdgeS004G030082P00LogY ^ 2)) = q11EdgeS004G030082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 4 q11EdgeS004G030082P00LogP4 q11EdgeS004G030082P00LogP5 q11EdgeS004G030082P00LogP4_exact hBridge19
theorem q11EdgeS004G030082P00LogP6_exact : (q11EdgeS004G030082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P00LogP6 := by
  have hBridge1 : q11EdgeS004G030082P00LogP6 = N3.frac (9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321) (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401) := rfl
  have hBridge2 : q11EdgeS004G030082P00LogP5 = N3.frac (1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649) (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001) := rfl
  have hBridge3 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hInt4 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge8 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge10 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge9.trans hBridge8
  have hInt11 : (1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1997852830953069460680085384752613156917176381382490913675213726520755716290300411174834829251037146488768649 : Int) * (4572068186083049831529 : Int) * (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 : Int) = (9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321 : Int) * 1368841674601008577907087593389464722968836472816097496551867010415979446793685267340688955723988247885441179207392037001 * 1064806377899246472887401 := rfl
  have hBridge15 : (q11EdgeS004G030082P00LogP5 * (q11EdgeS004G030082P00LogY ^ 2)) = N3.frac (9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321) (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321 : Int) * 1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 = (9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321 : Int) * 1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 := rfl
  have hBridge19 : (q11EdgeS004G030082P00LogP5 * (q11EdgeS004G030082P00LogY ^ 2)) = q11EdgeS004G030082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00LogY ^ 2) 5 q11EdgeS004G030082P00LogP5 q11EdgeS004G030082P00LogP6 q11EdgeS004G030082P00LogP5_exact hBridge19
def q11EdgeS004G030082P00LogPositive : QI := ⟨((43123261065 : Rat) / 34359738368), ((689972177041 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P00LogPositive_exact : logPos q11EdgeS004G030082P00LogArgument q11EdgeS004G030082P00LogK = q11EdgeS004G030082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P00LogArgument q11EdgeS004G030082P00LogK q11EdgeS004G030082P00LogDown q11EdgeS004G030082P00LogUp q11EdgeS004G030082P00LogY q11EdgeS004G030082P00LogH0 q11EdgeS004G030082P00LogP6 q11EdgeS004G030082P00LogPositive
    q11EdgeS004G030082P00LogDown_exact q11EdgeS004G030082P00LogUp_exact q11EdgeS004G030082P00LogY_exact q11EdgeS004G030082P00LogH0_exact q11EdgeS004G030082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P00LogDown = N3.frac (482138743661) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082P00LogUp = N3.frac (964277487323) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082P00LogY = N3.frac (-67617070227) (1031894557549) := rfl
  have hBridge7 : q11EdgeS004G030082P00LogH0 = N3.frac (75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596) (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055) := rfl
  have hBridge8 : q11EdgeS004G030082P00LogP6 = N3.frac (9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321) (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (482138743661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482138743660 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1031894557549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031894557548 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-67617070227 : Int) * 1 < (0 : Int) * 1031894557549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67617070226 rfl
  have hBridge16 : q11EdgeS004G030082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082P00LogY) = N3.frac (67617070227) (1031894557549) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-67617070227) (1031894557549))
  have hInt18 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-67617070227 : Int) * (75394325384768012415139141560945042362786290543713111076352070755097455293155026391600489400653009184000426130944947884596 : Int) * (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 : Int) = (-5097943394259147491577671212902915329932010619087075444990349527224297552786256291918888694731523661653432778494030438983582823523292 : Int) * 1031894557549 * 75286292103055471784889817636420559763286006004885362310352685572878869573652689703737892564819353633699264856406562035055 := rfl
  have hBridge22 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0) = N3.frac (-5097943394259147491577671212902915329932010619087075444990349527224297552786256291918888694731523661653432778494030438983582823523292) (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5097943394259147491577671212902915329932010619087075444990349527224297552786256291918888694731523661653432778494030438983582823523292 : Int) * (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 : Int) = (-10195886788518294983155342425805830659864021238174150889980699054448595105572512583837777389463047323306865556988060877967165647046584 : Int) * 1 * 77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) = N3.frac (-10195886788518294983155342425805830659864021238174150889980699054448595105572512583837777389463047323306865556988060877967165647046584) (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1504039300717498420868759145510151795844388756705964847863968016684102113361493898753831131187039843130099055655098012331251983226154099769415346547785053149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67617070227 : Int) * (9134319368876486281253984446605908076075087638293969743328710738267151461339141491874854376628278606499220862671513844190106934321 : Int) * (1504039300717498420868759145510151795844388756705964847863968016684102113361493898753831131187039843130099055655098012331251983226154099769415346547785053149 : Int) = (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867 : Int) * 1031894557549 * 1457551345449438912213408625145980356827529560084355711334231537342636646314228382859199197227027803629029890757298182265240188840861611498724401 := rfl
  have hBridge32 : ((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) = N3.frac (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867) (1504039300717498420868759145510151795844388756705964847863968016684102113361493898753831131187039843130099055655098012331251983226154099769415346547785053149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1031894557549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-67617070227 : Int) * (-67617070227 : Int) * (1064806377899246472887401 : Int) = (4572068186083049831529 : Int) * 1031894557549 * 1031894557549 := rfl
  have hBridge37 : (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) = N3.frac (4572068186083049831529) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082P00LogY ^ 2) = (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogY) := pow_two q11EdgeS004G030082P00LogY
  have hBridge39 : (q11EdgeS004G030082P00LogY ^ 2) = N3.frac (4572068186083049831529) (1064806377899246472887401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1064806377899246472887401 - (4572068186083049831529 : Int) * 1) * (1064806377899246472887401 : Int) = (1060234309713163423055872 : Int) * 1 * 1064806377899246472887401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2)) = N3.frac (1060234309713163423055872) (1064806377899246472887401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1504039300717498420868759145510151795844388756705964847863968016684102113361493898753831131187039843130099055655098012331251983226154099769415346547785053149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1064806377899246472887401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1497581253151145711827540529666182558875435373733186050071629867097851981843350150864314050420302508257202247878437803797653546497151429044197540124298313728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1060234309713163423055872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867 : Int) * 1064806377899246472887401 * (1497581253151145711827540529666182558875435373733186050071629867097851981843350150864314050420302508257202247878437803797653546497151429044197540124298313728 : Int) = (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867 : Int) * 1504039300717498420868759145510151795844388756705964847863968016684102113361493898753831131187039843130099055655098012331251983226154099769415346547785053149 * (1060234309713163423055872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))) = N3.frac (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867) (1497581253151145711827540529666182558875435373733186050071629867097851981843350150864314050420302508257202247878437803797653546497151429044197540124298313728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1497581253151145711827540529666182558875435373733186050071629867097851981843350150864314050420302508257202247878437803797653546497151429044197540124298313728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867 : Int) * (748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 : Int) = (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867 : Int) * 1 * 1497581253151145711827540529666182558875435373733186050071629867097851981843350150864314050420302508257202247878437803797653546497151429044197540124298313728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2)))) = N3.frac (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867) (748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G030082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G030082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((964277487323 : Int) * 549755813888 - (482138743661 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G030082P00LogUp - q11EdgeS004G030082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (964277487322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (482138743661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (964277487322 : Int) = (1 : Int) * 1099511627776 * (482138743661 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082P00LogUp - q11EdgeS004G030082P00LogDown) / q11EdgeS004G030082P00LogDown) = N3.frac (1) (964277487322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10195886788518294983155342425805830659864021238174150889980699054448595105572512583837777389463047323306865556988060877967165647046584 : Int) * 748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 - (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867 : Int) * 77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195) * (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) = (-5405014495569162539232143289943760350528502039547245900105924903044292043835870417504986590468339140899910122081074611009192788754323400225802996714755218309 : Int) * 77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 * 748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) = N3.frac (-5405014495569162539232143289943760350528502039547245900105924903044292043835870417504986590468339140899910122081074611009192788754323400225802996714755218309) (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5405014495569162539232143289943760350528502039547245900105924903044292043835870417504986590468339140899910122081074611009192788754323400225802996714755218309 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520) * (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 : Int) = (4929296282281292665100304203926968772472065384663512188047394434401872911275819462417445194324092494977051759810166406898834428160842038178641611030536399973763832361602443 : Int) * 41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) + ((q11EdgeS004G030082P00LogK : Rat) * L2.lo)) = N3.frac (4929296282281292665100304203926968772472065384663512188047394434401872911275819462417445194324092494977051759810166406898834428160842038178641611030536399973763832361602443) (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10195886788518294983155342425805830659864021238174150889980699054448595105572512583837777389463047323306865556988060877967165647046584 : Int) * 748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 + (617635914241167690968552739949717418173075659363702926605270598734778996648614405719991578279872622009779515692043274435005196516622733560867 : Int) * 77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195) * (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) = (-5405014495569094599281576761497753809727107570631246861783394895722365464070009591815355242883709941826299336092653535262466663994135549654186168214063522939 : Int) * 77687515079187198768472331673649490465022925340754538073707944901369756712875620509632400539639963720958268325128214349223300252880195 * 748790626575572855913770264833091279437717686866593025035814933548925990921675075432157025210151254128601123939218901898826773248575714522098770062149156864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) = N3.frac (-5405014495569094599281576761497753809727107570631246861783394895722365464070009591815355242883709941826299336092653535262466663994135549654186168214063522939) (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964277487322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5405014495569094599281576761497753809727107570631246861783394895722365464070009591815355242883709941826299336092653535262466663994135549654186168214063522939 : Int) * 964277487322 + (1 : Int) * 41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520) * (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) = (-5405014495526385436200281930269281471753451313797411687866109724907624669086745201327639754601523956123934357430747329536102711912626173963010620395682374779 : Int) * 41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 * 964277487322 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) + ((q11EdgeS004G030082P00LogUp - q11EdgeS004G030082P00LogDown) / q11EdgeS004G030082P00LogDown)) = N3.frac (-5405014495526385436200281930269281471753451313797411687866109724907624669086745201327639754601523956123934357430747329536102711912626173963010620395682374779) (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5405014495526385436200281930269281471753451313797411687866109724907624669086745201327639754601523956123934357430747329536102711912626173963010620395682374779 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520) * (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 : Int) = (4929296282285372207557334340855316540580964067723345166579991415802552748264560846815688973970794254608543710553216402266574696913418037006734502854916909553177328827937397 : Int) * 41183484461656507075257364565820020369074472777662616376969821345190929500692129148768636386558318977073061816657039604435472528671664298715432353418203627520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) + ((q11EdgeS004G030082P00LogUp - q11EdgeS004G030082P00LogDown) / q11EdgeS004G030082P00LogDown)) + ((q11EdgeS004G030082P00LogK : Rat) * L2.hi)) = N3.frac (4929296282285372207557334340855316540580964067723345166579991415802552748264560846815688973970794254608543710553216402266574696913418037006734502854916909553177328827937397) (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1379944354080 : Int) * 3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 ≤ (4929296282281292665100304203926968772472065384663512188047394434401872911275819462417445194324092494977051759810166406898834428160842038178641611030536399973763832361602443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242724363859633714432831553653804049379032206742260993282243795625277779667010675923138674348443195182674394215868648319969280714790422565934311815915013301488342708256768 rfl
  have hInt115 : (4929296282281292665100304203926968772472065384663512188047394434401872911275819462417445194324092494977051759810166406898834428160842038178641611030536399973763832361602443 : Int) * 1099511627776 < ((1379944354080 : Int)+1) * 3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3684838775260135103016486813905630876565722658681191038518009247090837170579049614296038227140654302478254505230336453116213936207174632777258013148436986698511657291743231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) + ((q11EdgeS004G030082P00LogK : Rat) * L2.lo))) = N3.frac (1379944354080) 1099511627776 := root129_rdn_cert (1379944354080 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1379944354082 : Int)-1) * 3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 < (4929296282285372207557334340855316540580964067723345166579991415802552748264560846815688973970794254608543710553216402266574696913418037006734502854916909553177328827937397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800665592250373285759336377726141365213951970380979857927474793422536574629698780715671694884546370454258620503026161812331528418309254782438397320857652385057600094339071 rfl
  have hInt119 : (4929296282285372207557334340855316540580964067723345166579991415802552748264560846815688973970794254608543710553216402266574696913418037006734502854916909553177328827937397 : Int) * 1099511627776 ≤ (1379944354082 : Int) * 3927563139119768817449318367559434925944754865423452031800253042716114950246060290219176901489097497660928899446205101436183216921965055343192324964352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3126897546869395531689981989833293560730802895042472173872778249293578375616361509503505206604551127206670278943178939623851688503655800560753927643494347614942399905660928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) + ((q11EdgeS004G030082P00LogUp - q11EdgeS004G030082P00LogDown) / q11EdgeS004G030082P00LogDown)) + ((q11EdgeS004G030082P00LogK : Rat) * L2.hi))) = N3.frac (1379944354082) 1099511627776 := root129_rup_cert (1379944354082 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082P00LogPositive.lo = N3.frac (43123261065) (34359738368) := rfl
  have hBridge122 : q11EdgeS004G030082P00LogPositive.hi = N3.frac (689972177041) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1379944354080 : Int) * 34359738368 = (43123261065 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) + ((q11EdgeS004G030082P00LogK : Rat) * L2.lo))) = q11EdgeS004G030082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1379944354082 : Int) * 549755813888 = (689972177041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082P00LogY * q11EdgeS004G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P00LogY) * q11EdgeS004G030082P00LogP6) / ((1 : Rat) - (q11EdgeS004G030082P00LogY ^ 2))))) + ((q11EdgeS004G030082P00LogUp - q11EdgeS004G030082P00LogDown) / q11EdgeS004G030082P00LogDown)) + ((q11EdgeS004G030082P00LogK : Rat) * L2.hi))) = q11EdgeS004G030082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082P00LogValue : QI := ⟨((43123261065 : Rat) / 34359738368), ((689972177041 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P00LogValue_exact : logI q11EdgeS004G030082P00LogArgument = q11EdgeS004G030082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P00LogArgument q11EdgeS004G030082P00LogK q11EdgeS004G030082P00LogPositive q11EdgeS004G030082P00LogValue q11EdgeS004G030082P00LogK_exact q11EdgeS004G030082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P00LogArgument = N3.frac (139497536714070136027209298499212444849555201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (139497536714070136027209298499212444849555201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139497536714070136027209298499212444849555200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P00LogPositive.lo = N3.frac (43123261065) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G030082P00LogPositive.hi = N3.frac (689972177041) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G030082P00LogValue.lo = N3.frac (43123261065) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G030082P00LogValue.hi = N3.frac (689972177041) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43123261065 : Int) * 34359738368 = (43123261065 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G030082P00LogPositive.lo = q11EdgeS004G030082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (689972177041 : Int) * 549755813888 = (689972177041 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G030082P00LogPositive.hi = q11EdgeS004G030082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P00AtanMagnitude : Rat := ((10259349220026018102399 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082P00AtanReduced : Rat := ((5851776678550000000000 : Rat) / 10259349220026018102399)
def q11EdgeS004G030082P00AtanRatio : Rat := ((1444204137073981897601 : Rat) / 26370475118602036204798)
def q11EdgeS004G030082P00AtanDown : Rat := ((60215799467 : Rat) / 1099511627776)
def q11EdgeS004G030082P00AtanUp : Rat := ((15053949867 : Rat) / 274877906944)
def q11EdgeS004G030082P00AtanIndex : Nat := 2
theorem q11EdgeS004G030082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P00AtanArgument = q11EdgeS004G030082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P00AtanArgument = N3.frac (10259349220026018102399) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (10259349220026018102399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10259349220026018102399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P00AtanMagnitude = N3.frac (10259349220026018102399) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10259349220026018102399 : Int) * 5851776678550000000000 = (10259349220026018102399 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P00AtanArgument = q11EdgeS004G030082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P00AtanMagnitude = q11EdgeS004G030082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P00AtanMagnitude = N3.frac (10259349220026018102399) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (10259349220026018102399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4407572541476018102398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (10259349220026018102399 : Int) = (5851776678550000000000 : Int) * 1 * (10259349220026018102399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082P00AtanMagnitude) = N3.frac (5851776678550000000000) (10259349220026018102399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082P00AtanReduced = N3.frac (5851776678550000000000) (10259349220026018102399) := rfl
  have hInt14 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 10259349220026018102399 = (5851776678550000000000 : Int) * 10259349220026018102399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082P00AtanMagnitude) = q11EdgeS004G030082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082P00AtanIndex_exact : atIdx q11EdgeS004G030082P00AtanReduced = q11EdgeS004G030082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P00AtanReduced = N3.frac (5851776678550000000000) (10259349220026018102399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10259349220026018102399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10259349220026018102398 rfl
  have hInt12 : (1 : Int) * 10259349220026018102399 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36554864208373981897601 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10259349220026018102399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10259349220026018102398 rfl
  have hInt24 : (3 : Int) * 10259349220026018102399 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16036165768321945692803 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10259349220026018102399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10259349220026018102398 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5851776678550000000000 : Int) * 8 < (5 : Int) * 10259349220026018102399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4482532671730090511994 rfl
  have hBridge37 : q11EdgeS004G030082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G030082P00AtanIndex]
theorem q11EdgeS004G030082P00AtanRatio_exact : (q11EdgeS004G030082P00AtanReduced - (q11EdgeS004G030082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P00AtanReduced * ((q11EdgeS004G030082P00AtanIndex : Rat) / 4)) = q11EdgeS004G030082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P00AtanReduced = N3.frac (5851776678550000000000) (10259349220026018102399) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G030082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20518698440052036204798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 2 - (1 : Int) * 10259349220026018102399) * (20518698440052036204798 : Int) = (1444204137073981897601 : Int) * 10259349220026018102399 * 2 := rfl
  have hBridge16 : (q11EdgeS004G030082P00AtanReduced - ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1444204137073981897601) (20518698440052036204798) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (1 : Int) * (10259349220026018102399 : Int) = (2925888339275000000000 : Int) * 10259349220026018102399 * 2 := rfl
  have hBridge22 : (q11EdgeS004G030082P00AtanReduced * ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2925888339275000000000) (10259349220026018102399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10259349220026018102399 + (2925888339275000000000 : Int) * 1) * (10259349220026018102399 : Int) = (13185237559301018102399 : Int) * 1 * 10259349220026018102399 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P00AtanReduced * ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13185237559301018102399) (10259349220026018102399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20518698440052036204798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10259349220026018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26370475118602036204798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13185237559301018102399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1444204137073981897601 : Int) * 10259349220026018102399 * (26370475118602036204798 : Int) = (1444204137073981897601 : Int) * 20518698440052036204798 * (13185237559301018102399 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P00AtanReduced - ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P00AtanReduced * ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1444204137073981897601) (26370475118602036204798) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P00AtanRatio = N3.frac (1444204137073981897601) (26370475118602036204798) := rfl
  have hInt35 : (26370475118602036204798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (26370475118602036204798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1444204137073981897601 : Int) * 26370475118602036204798 = (1444204137073981897601 : Int) * 26370475118602036204798 := rfl
  have hBridge38 : ((q11EdgeS004G030082P00AtanReduced - ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P00AtanReduced * ((q11EdgeS004G030082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P00AtanDown_exact : rdn q11EdgeS004G030082P00AtanRatio = q11EdgeS004G030082P00AtanDown := by
  have hBridge1 : q11EdgeS004G030082P00AtanRatio = N3.frac (1444204137073981897601) (26370475118602036204798) := rfl
  have hInt2 : 0 < (26370475118602036204798 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60215799467 : Int) * 26370475118602036204798 ≤ (1444204137073981897601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3794012483242748122710 rfl
  have hInt4 : (1444204137073981897601 : Int) * 1099511627776 < ((60215799467 : Int)+1) * 26370475118602036204798 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22576462635359288082087 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P00AtanRatio) = N3.frac (60215799467) 1099511627776 := root129_rdn_cert (60215799467 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60215799467 : Int) * 1099511627776 = (60215799467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P00AtanRatio) = q11EdgeS004G030082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P00AtanUp_exact : rup q11EdgeS004G030082P00AtanRatio = q11EdgeS004G030082P00AtanUp := by
  have hBridge1 : q11EdgeS004G030082P00AtanRatio = N3.frac (1444204137073981897601) (26370475118602036204798) := rfl
  have hInt2 : 0 < (26370475118602036204798 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60215799468 : Int)-1) * 26370475118602036204798 < (1444204137073981897601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3794012483242748122709 rfl
  have hInt4 : (1444204137073981897601 : Int) * 1099511627776 ≤ (60215799468 : Int) * 26370475118602036204798 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22576462635359288082088 rfl
  have hBridge5 : (rup q11EdgeS004G030082P00AtanRatio) = N3.frac (60215799468) 1099511627776 := root129_rup_cert (60215799468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P00AtanUp = N3.frac (15053949867) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60215799468 : Int) * 274877906944 = (15053949867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P00AtanRatio) = q11EdgeS004G030082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P00AtanH0 : Rat := ((8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G030082P00AtanH1 : Rat := ((2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G030082P00AtanH2 : Rat := ((1221807956331557542089141628072174590871855700135982306576926122612033828813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G030082P00AtanH3 : Rat := ((144351961231003417997631162997829823298271383237519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082P00AtanH4 : Rat := ((13265550533211871304411135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P00AtanP1 : Rat := ((3625942505449957484089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082P00AtanP2 : Rat := ((13147459052828714959204794343377702688159921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082P00AtanP3 : Rat := ((47671930618314475652683960331135484981104707651167195182044996969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082P00AtanP4 : Rat := ((172855679545807730688536536706888950877619083482654565830801227120897036527160870726241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082P00AtanP5 : Rat := ((626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082P00AtanP6 : Rat := ((2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082P00AtanH6_exact : hsum (-q11EdgeS004G030082P00AtanDown ^ 2) 6 0 = q11EdgeS004G030082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge8 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (-3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P00AtanH5_exact : hsum (-q11EdgeS004G030082P00AtanDown ^ 2) 5 1 = q11EdgeS004G030082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge8 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (-3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3625942505449957484089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH6)) = q11EdgeS004G030082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P00AtanDown ^ 2) 5 0 q11EdgeS004G030082P00AtanH6 q11EdgeS004G030082P00AtanH5 q11EdgeS004G030082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e0a8a76f927bfa53 : q11EdgeS004G030082P00AtanH4 = N3.frac (13265550533211871304411135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanH4_exact : hsum (-q11EdgeS004G030082P00AtanDown ^ 2) 4 2 = q11EdgeS004G030082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge8 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (-3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P00AtanH4 = N3.frac (13265550533211871304411135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0a8a76f927bfa53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3625942505449957484089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3625942505449957484089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH5) = N3.frac (-3625942505449957484089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3625942505449957484089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265550533211871304411135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH5)) = N3.frac (13265550533211871304411135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265550533211871304411135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265550533211871304411135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH5)) = q11EdgeS004G030082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P00AtanDown ^ 2) 4 1 q11EdgeS004G030082P00AtanH5 q11EdgeS004G030082P00AtanH4 q11EdgeS004G030082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d473eee41a3cbcd3 : q11EdgeS004G030082P00AtanH3 = N3.frac (144351961231003417997631162997829823298271383237519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanH3_exact : hsum (-q11EdgeS004G030082P00AtanDown ^ 2) 3 3 = q11EdgeS004G030082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge8 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (-3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P00AtanH3 = N3.frac (144351961231003417997631162997829823298271383237519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d473eee41a3cbcd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P00AtanH4 = N3.frac (13265550533211871304411135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0a8a76f927bfa53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3625942505449957484089 : Int) * (13265550533211871304411135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-48100123536567272076233634440313663952276931015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH4) = N3.frac (-48100123536567272076233634440313663952276931015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-48100123536567272076233634440313663952276931015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144351961231003417997631162997829823298271383237519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH4)) = N3.frac (144351961231003417997631162997829823298271383237519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144351961231003417997631162997829823298271383237519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144351961231003417997631162997829823298271383237519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH4)) = q11EdgeS004G030082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P00AtanDown ^ 2) 3 2 q11EdgeS004G030082P00AtanH4 q11EdgeS004G030082P00AtanH3 q11EdgeS004G030082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5f6ed01089f349b : q11EdgeS004G030082P00AtanH2 = N3.frac (1221807956331557542089141628072174590871855700135982306576926122612033828813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanH2_exact : hsum (-q11EdgeS004G030082P00AtanDown ^ 2) 2 4 = q11EdgeS004G030082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge8 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (-3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P00AtanH2 = N3.frac (1221807956331557542089141628072174590871855700135982306576926122612033828813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5f6ed01089f349b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P00AtanH3 = N3.frac (144351961231003417997631162997829823298271383237519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d473eee41a3cbcd3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3625942505449957484089 : Int) * (144351961231003417997631162997829823298271383237519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-523411911972559662416707988533588119318128079764326280269394976750335191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH3) = N3.frac (-523411911972559662416707988533588119318128079764326280269394976750335191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-523411911972559662416707988533588119318128079764326280269394976750335191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221807956331557542089141628072174590871855700135982306576926122612033828813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH3)) = N3.frac (1221807956331557542089141628072174590871855700135982306576926122612033828813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221807956331557542089141628072174590871855700135982306576926122612033828813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221807956331557542089141628072174590871855700135982306576926122612033828813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH3)) = q11EdgeS004G030082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P00AtanDown ^ 2) 2 3 q11EdgeS004G030082P00AtanH3 q11EdgeS004G030082P00AtanH2 q11EdgeS004G030082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f1ed7350a5c1e14d : q11EdgeS004G030082P00AtanH1 = N3.frac (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanH1_exact : hsum (-q11EdgeS004G030082P00AtanDown ^ 2) 1 5 = q11EdgeS004G030082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge8 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (-3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P00AtanH1 = N3.frac (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1ed7350a5c1e14d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P00AtanH2 = N3.frac (1221807956331557542089141628072174590871855700135982306576926122612033828813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5f6ed01089f349b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3625942505449957484089 : Int) * (1221807956331557542089141628072174590871855700135982306576926122612033828813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4430205402359539998785215537744961948756199645565445621177057694071787840260683071213055197256357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH2) = N3.frac (-4430205402359539998785215537744961948756199645565445621177057694071787840260683071213055197256357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4430205402359539998785215537744961948756199645565445621177057694071787840260683071213055197256357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH2)) = N3.frac (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH2)) = q11EdgeS004G030082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P00AtanDown ^ 2) 1 4 q11EdgeS004G030082P00AtanH2 q11EdgeS004G030082P00AtanH1 q11EdgeS004G030082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_96eef1193f7f3d6e : q11EdgeS004G030082P00AtanH0 = N3.frac (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanH0_exact : hsum (-q11EdgeS004G030082P00AtanDown ^ 2) 0 6 = q11EdgeS004G030082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge8 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (-3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P00AtanH0 = N3.frac (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96eef1193f7f3d6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P00AtanH1 = N3.frac (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1ed7350a5c1e14d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3625942505449957484089 : Int) * (2462634821086291605167464855088087730417367523676368503667655999340591995436379152205308155214488923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8929372273177935972327340877785716658603079219957447190355677193501644550582753008555496659605544031268637456953039246147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH1) = N3.frac (-8929372273177935972327340877785716658603079219957447190355677193501644550582753008555496659605544031268637456953039246147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8929372273177935972327340877785716658603079219957447190355677193501644550582753008555496659605544031268637456953039246147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH1)) = N3.frac (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P00AtanDown ^ 2)) * q11EdgeS004G030082P00AtanH1)) = q11EdgeS004G030082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P00AtanDown ^ 2) 0 5 q11EdgeS004G030082P00AtanH1 q11EdgeS004G030082P00AtanH0 q11EdgeS004G030082P00AtanH1_exact hBridge33
theorem q11EdgeS004G030082P00AtanP0_exact : (q11EdgeS004G030082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c72ba7fba16c549b : q11EdgeS004G030082P00AtanP1 = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanP1_exact : (q11EdgeS004G030082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P00AtanP1 = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c72ba7fba16c549b
  have hBridge2 : q11EdgeS004G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge10 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3625942505449957484089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00AtanP0 * (q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3625942505449957484089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3625942505449957484089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P00AtanP0 * (q11EdgeS004G030082P00AtanDown ^ 2)) = q11EdgeS004G030082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00AtanDown ^ 2) 0 q11EdgeS004G030082P00AtanP0 q11EdgeS004G030082P00AtanP1 q11EdgeS004G030082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_85c32cd6af69c4ab : q11EdgeS004G030082P00AtanP2 = N3.frac (13147459052828714959204794343377702688159921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanP2_exact : (q11EdgeS004G030082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P00AtanP2 = N3.frac (13147459052828714959204794343377702688159921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85c32cd6af69c4ab
  have hBridge2 : q11EdgeS004G030082P00AtanP1 = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c72ba7fba16c549b
  have hBridge3 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge10 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3625942505449957484089 : Int) * (3625942505449957484089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13147459052828714959204794343377702688159921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00AtanP1 * (q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (13147459052828714959204794343377702688159921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13147459052828714959204794343377702688159921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13147459052828714959204794343377702688159921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P00AtanP1 * (q11EdgeS004G030082P00AtanDown ^ 2)) = q11EdgeS004G030082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00AtanDown ^ 2) 1 q11EdgeS004G030082P00AtanP1 q11EdgeS004G030082P00AtanP2 q11EdgeS004G030082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b44dec086b04a845 : q11EdgeS004G030082P00AtanP3 = N3.frac (47671930618314475652683960331135484981104707651167195182044996969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanP3_exact : (q11EdgeS004G030082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P00AtanP3 = N3.frac (47671930618314475652683960331135484981104707651167195182044996969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b44dec086b04a845
  have hBridge2 : q11EdgeS004G030082P00AtanP2 = N3.frac (13147459052828714959204794343377702688159921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85c32cd6af69c4ab
  have hBridge3 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge10 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13147459052828714959204794343377702688159921 : Int) * (3625942505449957484089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (47671930618314475652683960331135484981104707651167195182044996969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00AtanP2 * (q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (47671930618314475652683960331135484981104707651167195182044996969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47671930618314475652683960331135484981104707651167195182044996969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (47671930618314475652683960331135484981104707651167195182044996969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P00AtanP2 * (q11EdgeS004G030082P00AtanDown ^ 2)) = q11EdgeS004G030082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00AtanDown ^ 2) 2 q11EdgeS004G030082P00AtanP2 q11EdgeS004G030082P00AtanP3 q11EdgeS004G030082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edabf10f2e7de986 : q11EdgeS004G030082P00AtanP4 = N3.frac (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanP4_exact : (q11EdgeS004G030082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P00AtanP4 = N3.frac (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edabf10f2e7de986
  have hBridge2 : q11EdgeS004G030082P00AtanP3 = N3.frac (47671930618314475652683960331135484981104707651167195182044996969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b44dec086b04a845
  have hBridge3 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge10 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47671930618314475652683960331135484981104707651167195182044996969 : Int) * (3625942505449957484089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00AtanP3 * (q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P00AtanP3 * (q11EdgeS004G030082P00AtanDown ^ 2)) = q11EdgeS004G030082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00AtanDown ^ 2) 3 q11EdgeS004G030082P00AtanP3 q11EdgeS004G030082P00AtanP4 q11EdgeS004G030082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f8cdf8f5783b4e4 : q11EdgeS004G030082P00AtanP5 = N3.frac (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanP5_exact : (q11EdgeS004G030082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P00AtanP5 = N3.frac (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f8cdf8f5783b4e4
  have hBridge2 : q11EdgeS004G030082P00AtanP4 = N3.frac (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edabf10f2e7de986
  have hBridge3 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge10 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172855679545807730688536536706888950877619083482654565830801227120897036527160870726241 : Int) * (3625942505449957484089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00AtanP4 * (q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P00AtanP4 * (q11EdgeS004G030082P00AtanDown ^ 2)) = q11EdgeS004G030082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00AtanDown ^ 2) 4 q11EdgeS004G030082P00AtanP4 q11EdgeS004G030082P00AtanP5 q11EdgeS004G030082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_96c1899804841dac : q11EdgeS004G030082P00AtanP6 = N3.frac (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanP6_exact : (q11EdgeS004G030082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P00AtanP6 = N3.frac (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96c1899804841dac
  have hBridge2 : q11EdgeS004G030082P00AtanP5 = N3.frac (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f8cdf8f5783b4e4
  have hBridge3 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60215799467 : Int) * (60215799467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3625942505449957484089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P00AtanDown ^ 2) = (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanDown) := pow_two q11EdgeS004G030082P00AtanDown
  have hBridge10 : (q11EdgeS004G030082P00AtanDown ^ 2) = N3.frac (3625942505449957484089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (626764755773581051940083609418941749032001237570106811820572112136115284690742891731664700079850970632279449 : Int) * (3625942505449957484089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P00AtanP5 * (q11EdgeS004G030082P00AtanDown ^ 2)) = N3.frac (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P00AtanP5 * (q11EdgeS004G030082P00AtanDown ^ 2)) = q11EdgeS004G030082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P00AtanDown ^ 2) 5 q11EdgeS004G030082P00AtanP5 q11EdgeS004G030082P00AtanP6 q11EdgeS004G030082P00AtanP5_exact hBridge19
def q11EdgeS004G030082P00AtanSeries : QI := ⟨((8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773 : Rat) / (45045 * 2 ^ 520)), ((8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G030082P00AtanShifted : QI := ⟨((7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G030082P00AtanPositive : QI := ⟨((3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401 : Rat) / (859165191650390625 * 2 ^ 520)), ((15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P00AtanValue : QI := ⟨((1157167183253 : Rat) / 1099511627776), ((1157167183255 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4e7aa603321ef0ad : q11EdgeS004G030082P00AtanSeries.lo = N3.frac (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79c2a84eaa9a38a3 : q11EdgeS004G030082P00AtanSeries.hi = N3.frac (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanSeries_exact : atser q11EdgeS004G030082P00AtanRatio = q11EdgeS004G030082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P00AtanRatio q11EdgeS004G030082P00AtanDown q11EdgeS004G030082P00AtanUp q11EdgeS004G030082P00AtanH0 q11EdgeS004G030082P00AtanP6 q11EdgeS004G030082P00AtanSeries
    q11EdgeS004G030082P00AtanDown_exact q11EdgeS004G030082P00AtanUp_exact q11EdgeS004G030082P00AtanH0_exact q11EdgeS004G030082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P00AtanDown = N3.frac (60215799467) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P00AtanUp = N3.frac (15053949867) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G030082P00AtanH0 = N3.frac (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96eef1193f7f3d6e
  have hBridge7 : q11EdgeS004G030082P00AtanP6 = N3.frac (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96c1899804841dac
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60215799467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60215799467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G030082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (60215799467 : Int) * (8938566455297960327185432590112650427893827492933302024767878993219842365737771986383165652456072041894135853428617025301693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (538242925194674998795919717369869765105926459481563074329567668678647880540616549439418957552937050101202507393312507194708810863597631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanH0) = N3.frac (538242925194674998795919717369869765105926459481563074329567668678647880540616549439418957552937050101202507393312507194708810863597631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60215799467 : Int) * (2272612968877389184915698939710841293200629065093337734376028499613752349609703648169960740419548897424751279314844831443219186961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (136847206800024379269398308653772542277232030381912114650891044504618598439497990595500677478366397853929775757574401526406302758970357149787 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanP6) = N3.frac (136847206800024379269398308653772542277232030381912114650891044504618598439497990595500677478366397853929775757574401526406302758970357149787) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (136847206800024379269398308653772542277232030381912114650891044504618598439497990595500677478366397853929775757574401526406302758970357149787 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (136847206800024379269398308653772542277232030381912114650891044504618598439497990595500677478366397853929775757574401526406302758970357149787 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanP6) / (13 : Rat)) = N3.frac (136847206800024379269398308653772542277232030381912114650891044504618598439497990595500677478366397853929775757574401526406302758970357149787) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((538242925194674998795919717369869765105926459481563074329567668678647880540616549439418957552937050101202507393312507194708810863597631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (136847206800024379269398308653772542277232030381912114650891044504618598439497990595500677478366397853929775757574401526406302758970357149787 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanH0) - ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanP6) / (13 : Rat))) = N3.frac (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((538242925194674998795919717369869765105926459481563074329567668678647880540616549439418957552937050101202507393312507194708810863597631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (136847206800024379269398308653772542277232030381912114650891044504618598439497990595500677478366397853929775757574401526406302758970357149787 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8459045003405724633581862473878117731909227264618797202062805333091948595887453882105944492707374683736611494204469617985576077977708739199088378626170814709683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanH0) + ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanP6) / (13 : Rat))) = N3.frac (8459045003405724633581862473878117731909227264618797202062805333091948595887453882105944492707374683736611494204469617985576077977708739199088378626170814709683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15053949867 : Int) * 1099511627776 - (60215799467 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G030082P00AtanUp - q11EdgeS004G030082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8459045003405724633581862473878117731909227264618797202062805333091948595887453882105944492707374683736611494204469617985576077977708739199088378626170814709683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanH0) + ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P00AtanUp - q11EdgeS004G030082P00AtanDown)) = N3.frac (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G030082P00AtanSeries.lo = N3.frac (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e7aa603321ef0ad
  have hBridge52 : q11EdgeS004G030082P00AtanSeries.hi = N3.frac (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c2a84eaa9a38a3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanH0) - ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanP6) / (13 : Rat))) = q11EdgeS004G030082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanH0) + ((q11EdgeS004G030082P00AtanDown * q11EdgeS004G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P00AtanUp - q11EdgeS004G030082P00AtanDown)) = q11EdgeS004G030082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a078339af6ef7996 : q11EdgeS004G030082P00AtanShifted.lo = N3.frac (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88e3c4806dff659a : q11EdgeS004G030082P00AtanShifted.hi = N3.frac (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanShifted_exact : atanS q11EdgeS004G030082P00AtanReduced = q11EdgeS004G030082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P00AtanReduced q11EdgeS004G030082P00AtanRatio q11EdgeS004G030082P00AtanIndex q11EdgeS004G030082P00AtanSeries q11EdgeS004G030082P00AtanShifted
    q11EdgeS004G030082P00AtanIndex_exact q11EdgeS004G030082P00AtanRatio_exact q11EdgeS004G030082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P00AtanSeries.lo = N3.frac (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e7aa603321ef0ad
  have hBridge9 : q11EdgeS004G030082P00AtanSeries.hi = N3.frac (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c2a84eaa9a38a3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8459045003405723685230719349709169394978948293975079220844834786440994065212515465099057306986299856916916569125332490252230077987106161203410258961595766685773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G030082P00AtanSeries.lo) = N3.frac (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8459045003546343797030846343940701779125260440861242805399148958582399321133778752081080835065693872149106490045364022097939839306034193263561919437792655687603 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G030082P00AtanSeries.hi) = N3.frac (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P00AtanShifted.lo = N3.frac (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a078339af6ef7996
  have hBridge21 : q11EdgeS004G030082P00AtanShifted.hi = N3.frac (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88e3c4806dff659a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G030082P00AtanSeries.lo) = q11EdgeS004G030082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G030082P00AtanSeries.hi) = q11EdgeS004G030082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dc21c6b515cfbd94 : q11EdgeS004G030082P00AtanPositive.lo = N3.frac (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc659f11ee78eea0 : q11EdgeS004G030082P00AtanPositive.hi = N3.frac (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P00AtanPositive_exact : atanP q11EdgeS004G030082P00AtanMagnitude = q11EdgeS004G030082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P00AtanMagnitude q11EdgeS004G030082P00AtanReduced q11EdgeS004G030082P00AtanShifted q11EdgeS004G030082P00AtanPositive
    q11EdgeS004G030082P00AtanReduced_exact q11EdgeS004G030082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P00AtanMagnitude = N3.frac (10259349220026018102399) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (10259349220026018102399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4407572541476018102398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082P00AtanShifted.lo = N3.frac (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a078339af6ef7996
  have hBridge24 : q11EdgeS004G030082P00AtanShifted.hi = N3.frac (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88e3c4806dff659a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1528639164789011636284054049455024393130557376410921686159060883271365037297906654018944184433183834188899999497040168427317259385866800921420647609768767311121331395121189031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P00AtanShifted.hi) = N3.frac (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7643195823931647602506129603246284376250398117898889220810499783341299096630109624098481267202667320466697695083960575140184899463414256330841647048199104355737625207552257213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P00AtanShifted.lo) = N3.frac (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082P00AtanPositive.lo = N3.frac (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc21c6b515cfbd94
  have hBridge46 : q11EdgeS004G030082P00AtanPositive.hi = N3.frac (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc659f11ee78eea0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P00AtanShifted.hi) = q11EdgeS004G030082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P00AtanShifted.lo) = q11EdgeS004G030082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082P00AtanValue_exact : atanI q11EdgeS004G030082P00AtanArgument = q11EdgeS004G030082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P00AtanArgument q11EdgeS004G030082P00AtanMagnitude q11EdgeS004G030082P00AtanPositive q11EdgeS004G030082P00AtanValue
    q11EdgeS004G030082P00AtanMagnitude_exact q11EdgeS004G030082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P00AtanArgument = N3.frac (10259349220026018102399) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (10259349220026018102399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10259349220026018102399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P00AtanPositive.lo = N3.frac (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc21c6b515cfbd94
  have hBridge10 : q11EdgeS004G030082P00AtanPositive.hi = N3.frac (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc659f11ee78eea0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1157167183253 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1634300627205128510943908352476953472684839171877498576010569924252435998981668125912201830307376061343702928119846747194672697945167235655072687365247414714081172486331826176 rfl
  have hInt13 : (3103635430903087749710539676118055298255329186375463625418495582063158393539033676502777005106793636108435365702530450454728583706079618160000106785954221517575652551308013401 : Int) * 1099511627776 < ((1157167183253 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1314696971448505699750974245395030603547133647402698492834927269265370938199303180582136195869030993833530885610672120777531128477020914946670983140021423685918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P00AtanPositive.lo) = N3.frac (1157167183253) 1099511627776 := root129_rdn_cert (1157167183253 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1157167183255 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8171602675124182311672633807461526953378143806486004485636700091213899238833821829273827049155892981360530482564065225941707758161414024160983542654048801405000089241839992831 rfl
  have hInt17 : (15518177154528849327540563964585454935946406760979836938983081863813322984275729458348069853926744313682337581568302695649475161339580810775567220590970543552790886287225475907 : Int) * 1099511627776 ≤ (1157167183255 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6573385318143988741801779181898393427781720289914980858590785876375135447071034703197863081726142294525638586088529113919311373949526728847734809872295390594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G030082P00AtanPositive.hi) = N3.frac (1157167183255) 1099511627776 := root129_rup_cert (1157167183255 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P00AtanValue.lo = N3.frac (1157167183253) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082P00AtanValue.hi = N3.frac (1157167183255) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157167183253 : Int) * 1099511627776 = (1157167183253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P00AtanPositive.lo) = q11EdgeS004G030082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1157167183255 : Int) * 1099511627776 = (1157167183255 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P00AtanPositive.hi) = q11EdgeS004G030082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P00 : EV := ⟨⟨((25470646037 : Rat) / 68719476736), ((101882584149 : Rat) / 274877906944)⟩, ⟨((43123261065 : Rat) / 68719476736), ((689972177041 : Rat) / 1099511627776)⟩, ⟨((1157167183253 : Rat) / 1099511627776), ((1157167183255 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082P00AtU_exact : edge q11EdgeS004G030082P00U q11EdgeS004G030082Y = q11EdgeS004G030082P00 := by
  refine q11Edge082_exact q11EdgeS004G030082P00U q11EdgeS004G030082Y q11EdgeS004G030082P00LogArgument q11EdgeS004G030082P00AtanArgument q11EdgeS004G030082P00LogValue q11EdgeS004G030082P00AtanValue q11EdgeS004G030082P00
    q11EdgeS004G030082P00LogArgument_exact q11EdgeS004G030082P00AtanArgument_exact q11EdgeS004G030082P00LogValue_exact q11EdgeS004G030082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P00U = N3.frac (10259349220026018102399) (6305973962953478005000) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (10259349220026018102399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10259349220026018102399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P00LogValue.lo = N3.frac (43123261065) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G030082P00LogValue.hi = N3.frac (689972177041) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (43123261065 : Int) * (68719476736 : Int) = (43123261065 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.lo) = N3.frac (43123261065) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (689972177041 : Int) * (1099511627776 : Int) = (689972177041 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.hi) = N3.frac (689972177041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P00AtanValue.lo = N3.frac (1157167183253) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082P00AtanValue.hi = N3.frac (1157167183255) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((43123261065 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-25596215671 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.lo) - (1 : Rat)) = N3.frac (-25596215671) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (433343231045003257614885191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10259349220026018102399 : Int) * (-25596215671 : Int) * (433343231045003257614885191680000 : Int) = (-262600515279891591580354966494729 : Int) * 6305973962953478005000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.lo) - (1 : Rat))) = N3.frac (-262600515279891591580354966494729) (433343231045003257614885191680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (1157167183253 : Int) * (10833580776125081440372129792 : Int) = (10580443650223905506754921875 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.lo) = N3.frac (10580443650223905506754921875) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (433343231045003257614885191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (433343231045003257614885191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-262600515279891591580354966494729 : Int) * 10833580776125081440372129792 + (10580443650223905506754921875 : Int) * 433343231045003257614885191680000) * (433343231045003257614885191680000 : Int) = (160617230729064628689841908505271 : Int) * 433343231045003257614885191680000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.lo)) = N3.frac (160617230729064628689841908505271) (433343231045003257614885191680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((689972177041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-409539450735 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.hi) - (1 : Rat)) = N3.frac (-409539450735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386698339344010424367632613376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10259349220026018102399 : Int) * (-409539450735 : Int) * (1386698339344010424367632613376000 : Int) = (-840321648893601223213130689162653 : Int) * 6305973962953478005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.hi) - (1 : Rat))) = N3.frac (-840321648893601223213130689162653) (1386698339344010424367632613376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (1157167183255 : Int) * (10833580776125081440372129792 : Int) = (10580443650242192308875390625 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.hi) = N3.frac (10580443650242192308875390625) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386698339344010424367632613376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386698339344010424367632613376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-840321648893601223213130689162653 : Int) * 10833580776125081440372129792 + (10580443650242192308875390625 : Int) * 1386698339344010424367632613376000) * (1386698339344010424367632613376000 : Int) = (513975138337399392322919310837347 : Int) * 1386698339344010424367632613376000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.hi)) = N3.frac (513975138337399392322919310837347) (1386698339344010424367632613376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (433343231045003257614885191680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (407530336592 : Int) * 433343231045003257614885191680000 ≤ (160617230729064628689841908505271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152215649142457781946138331447296 rfl
  have hInt80 : (160617230729064628689841908505271 : Int) * 1099511627776 < ((407530336592 : Int)+1) * 433343231045003257614885191680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281127581902545475668746860232703 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.lo))) = N3.frac (407530336592) 1099511627776 := root129_rdn_cert (407530336592 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386698339344010424367632613376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((407530336596 : Int)-1) * 1386698339344010424367632613376000 < (513975138337399392322919310837347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156688411876140338654738248630271 rfl
  have hInt84 : (513975138337399392322919310837347 : Int) * 1099511627776 ≤ (407530336596 : Int) * 1386698339344010424367632613376000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230009927467870085712894364745728 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.hi))) = N3.frac (407530336596) 1099511627776 := root129_rup_cert (407530336596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P00.g.lo = N3.frac (25470646037) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (407530336592 : Int) * 68719476736 = (25470646037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.lo))) = q11EdgeS004G030082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P00.g.hi = N3.frac (101882584149) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407530336596 : Int) * 274877906944 = (101882584149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P00AtanValue.hi))) = q11EdgeS004G030082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P00.l.lo = N3.frac (43123261065) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (43123261065 : Int) * 68719476736 = (43123261065 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.lo) = q11EdgeS004G030082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P00.l.hi = N3.frac (689972177041) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (689972177041 : Int) * 1099511627776 = (689972177041 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P00LogValue.hi) = q11EdgeS004G030082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P00.a.lo = N3.frac (1157167183253) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1157167183253 : Int) * 1099511627776 = (1157167183253 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082P00AtanValue.lo = q11EdgeS004G030082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P00.a.hi = N3.frac (1157167183255) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1157167183255 : Int) * 1099511627776 = (1157167183255 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082P00AtanValue.hi = q11EdgeS004G030082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P00_exact : edge (q11EdgeS004G030082X - pinnedEdge 0) q11EdgeS004G030082Y = q11EdgeS004G030082P00 := by
  rw [q11EdgeS004G030082P00U_exact]
  exact q11EdgeS004G030082P00AtU_exact

end Li2Lean.P0.Q11Data
end
