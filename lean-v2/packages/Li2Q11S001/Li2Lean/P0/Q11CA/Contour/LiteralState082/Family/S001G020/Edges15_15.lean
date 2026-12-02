/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082E2U : Rat := ((2008817343553097223241 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082E2LogArgument : Rat := ((4318046795774053118051743475682904590544081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082E2AtanArgument : Rat := ((2008817343553097223241 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082E2U_exact : q11EdgeS001G020082X - 2 = q11EdgeS001G020082E2U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 1 - (2 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (2008817343553097223241 : Int) * 5010781627963400045000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082X - (2 : Rat)) = N3.frac (2008817343553097223241) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082E2U = N3.frac (2008817343553097223241) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2008817343553097223241 : Int) * 5010781627963400045000 = (2008817343553097223241 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X - (2 : Rat)) = q11EdgeS001G020082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082E2LogArgument_exact : q11EdgeS001G020082E2U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082E2LogArgument := by
  have hBridge1 : q11EdgeS001G020082E2U = N3.frac (2008817343553097223241) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2008817343553097223241 : Int) * (2008817343553097223241 : Int) * (25107932523135541619802086076706002025000000 : Int) = (4035347119759722238129243475682904590544081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082E2U * q11EdgeS001G020082E2U) = N3.frac (4035347119759722238129243475682904590544081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2U ^ 2) = (q11EdgeS001G020082E2U * q11EdgeS001G020082E2U) := pow_two q11EdgeS001G020082E2U
  have hBridge8 : (q11EdgeS001G020082E2U ^ 2) = N3.frac (4035347119759722238129243475682904590544081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4035347119759722238129243475682904590544081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (4318046795774053118051743475682904590544081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082E2U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (4318046795774053118051743475682904590544081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082E2LogArgument = N3.frac (4318046795774053118051743475682904590544081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4318046795774053118051743475682904590544081 : Int) * 25107932523135541619802086076706002025000000 = (4318046795774053118051743475682904590544081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082E2U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082E2AtanArgument_exact : q11EdgeS001G020082E2U / q11EdgeS001G020082Y = q11EdgeS001G020082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G020082E2U = N3.frac (2008817343553097223241) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2008817343553097223241 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (2008817343553097223241 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082E2U / q11EdgeS001G020082Y) = N3.frac (2008817343553097223241) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082E2AtanArgument = N3.frac (2008817343553097223241) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2008817343553097223241 : Int) * 531695096850000000000 = (2008817343553097223241 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082E2U / q11EdgeS001G020082Y) = q11EdgeS001G020082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082E2LogK : Int := -2
def q11EdgeS001G020082E2LogDown : Rat := ((189093333625 : Rat) / 274877906944)
def q11EdgeS001G020082E2LogUp : Rat := ((756373334501 : Rat) / 1099511627776)
def q11EdgeS001G020082E2LogY : Rat := ((-85784573319 : Rat) / 463971240569)
theorem q11EdgeS001G020082E2LogK_exact : logRed q11EdgeS001G020082E2LogArgument = q11EdgeS001G020082E2LogK := by
  have hBridge1 : q11EdgeS001G020082E2LogArgument = N3.frac (4318046795774053118051743475682904590544081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4882079813639928751309856472750151697350321 : Int) * 4318046795774053118051743475682904590544081 + (-839617084225317426441051428089611970521738 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082E2LogArgument.num = (4318046795774053118051743475682904590544081 : Int) ∧ q11EdgeS001G020082E2LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (4882079813639928751309856472750151697350321) (-839617084225317426441051428089611970521738) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4318046795774053118051743475682904590544081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4318046795774053118051743475682904590544081 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4318046795774053118051743475682904590544081 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3138491565391942702475260759588250253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4318046795774053118051743475682904590544081 : Int) * 8 * (3138491565391942702475260759588250253125000 : Int) = (4318046795774053118051743475682904590544081 : Int) * 25107932523135541619802086076706002025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G020082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4318046795774053118051743475682904590544081) (3138491565391942702475260759588250253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3138491565391942702475260759588250253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3138491565391942702475260759588250253124999 rfl
  have hInt42 : (4 : Int) * 3138491565391942702475260759588250253125000 < (4318046795774053118051743475682904590544081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400174125754388544254187388695712759132242 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G020082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4318046795774053118051743475682904590544081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G020082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G020082E2LogDown_exact : rdn (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK) = q11EdgeS001G020082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G020082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G020082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G020082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G020082E2LogArgument = N3.frac (4318046795774053118051743475682904590544081) (25107932523135541619802086076706002025000000) := rfl
  have hInt11 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4318046795774053118051743475682904590544081 : Int) * 4 * (6276983130783885404950521519176500506250000 : Int) = (4318046795774053118051743475682904590544081 : Int) * 25107932523135541619802086076706002025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK) = N3.frac (4318046795774053118051743475682904590544081) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6276983130783885404950521519176500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (756373334500 : Int) * 6276983130783885404950521519176500506250000 ≤ (4318046795774053118051743475682904590544081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3213179125851989769362917611574687166993856 rfl
  have hInt19 : (4318046795774053118051743475682904590544081 : Int) * 1099511627776 < ((756373334500 : Int)+1) * 6276983130783885404950521519176500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3063804004931895635587603907601813339256143 rfl
  have hBridge20 : (rdn (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK)) = N3.frac (756373334500) 1099511627776 := root129_rdn_cert (756373334500 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G020082E2LogDown = N3.frac (189093333625) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (756373334500 : Int) * 274877906944 = (189093333625 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK)) = q11EdgeS001G020082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G020082E2LogUp_exact : rup (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK) = q11EdgeS001G020082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G020082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G020082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G020082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G020082E2LogArgument = N3.frac (4318046795774053118051743475682904590544081) (25107932523135541619802086076706002025000000) := rfl
  have hInt18 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4318046795774053118051743475682904590544081 : Int) * 4 * (6276983130783885404950521519176500506250000 : Int) = (4318046795774053118051743475682904590544081 : Int) * 25107932523135541619802086076706002025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK) = N3.frac (4318046795774053118051743475682904590544081) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6276983130783885404950521519176500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((756373334501 : Int)-1) * 6276983130783885404950521519176500506250000 < (4318046795774053118051743475682904590544081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213179125851989769362917611574687166993855 rfl
  have hInt26 : (4318046795774053118051743475682904590544081 : Int) * 1099511627776 ≤ (756373334501 : Int) * 6276983130783885404950521519176500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3063804004931895635587603907601813339256144 rfl
  have hBridge27 : (rup (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK)) = N3.frac (756373334501) 1099511627776 := root129_rup_cert (756373334501 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G020082E2LogUp = N3.frac (756373334501) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (756373334501 : Int) * 1099511627776 = (756373334501 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G020082E2LogArgument / pow2z q11EdgeS001G020082E2LogK)) = q11EdgeS001G020082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G020082E2LogY_exact : logCoordinate q11EdgeS001G020082E2LogDown = q11EdgeS001G020082E2LogY := by
  have hBridge1 : q11EdgeS001G020082E2LogDown = N3.frac (189093333625) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((189093333625 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-85784573319 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082E2LogDown - (1 : Rat)) = N3.frac (-85784573319) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((189093333625 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (463971240569 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082E2LogDown + (1 : Rat)) = N3.frac (463971240569) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-85784573319 : Int) * 274877906944 * (463971240569 : Int) = (-85784573319 : Int) * 274877906944 * (463971240569 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082E2LogDown - (1 : Rat)) / (q11EdgeS001G020082E2LogDown + (1 : Rat))) = N3.frac (-85784573319) (463971240569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082E2LogDown = ((q11EdgeS001G020082E2LogDown - (1 : Rat)) / (q11EdgeS001G020082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082E2LogDown = N3.frac (-85784573319) (463971240569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt23 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-85784573319 : Int) * 463971240569 = (-85784573319 : Int) * 463971240569 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082E2LogDown = q11EdgeS001G020082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082E2LogH0 : Rat := ((180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212 : Rat) / 177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385)
def q11EdgeS001G020082E2LogH1 : Rat := ((844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521 : Rat) / 2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355)
def q11EdgeS001G020082E2LogH2 : Rat := ((787403052405433177601587856987259830352337097448923530923433151256336992 : Rat) / 3840670931310116692147002327947513628079164099592414474638516252020231185)
def q11EdgeS001G020082E2LogH3 : Rat := ((523682142170563379897468143089194206088504139991 : Rat) / 3568247507540305532150462390691960575985108534317)
def q11EdgeS001G020082E2LogH4 : Rat := ((2434193370002211565963220 : Rat) / 21311661895438550272932339)
def q11EdgeS001G020082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082E2LogP1 : Rat := ((7358993019522886675761 : Rat) / 215269312075136871443761)
def q11EdgeS001G020082E2LogP2 : Rat := ((54154778261386573154580041500606389144929121 : Rat) / 46340876721302669248707303775220267220585825121)
def q11EdgeS001G020082E2LogP3 : Rat := ((398524635199353561086557825663050503076580277574515842329653736081 : Rat) / 9975768652753549849732473579084450982023802856084193440619522732520081)
def q11EdgeS001G020082E2LogP4 : Rat := ((2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641 : Rat) / 2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641)
def q11EdgeS001G020082E2LogP5 : Rat := ((21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801 : Rat) / 462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801)
def q11EdgeS001G020082E2LogP6 : Rat := ((158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561 : Rat) / 99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561)
theorem q11EdgeS001G020082E2LogH6_exact : hsum (q11EdgeS001G020082E2LogY ^ 2) 6 0 = q11EdgeS001G020082E2LogH6 := by
  have hBridge1 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt2 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge6 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge8 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082E2LogH5_exact : hsum (q11EdgeS001G020082E2LogY ^ 2) 5 1 = q11EdgeS001G020082E2LogH5 := by
  have hBridge1 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt2 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge6 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge8 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7358993019522886675761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 215269312075136871443761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH6)) = q11EdgeS001G020082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 5 0 q11EdgeS001G020082E2LogH6 q11EdgeS001G020082E2LogH5 q11EdgeS001G020082E2LogH6_exact hBridge32
theorem q11EdgeS001G020082E2LogH4_exact : hsum (q11EdgeS001G020082E2LogY ^ 2) 4 2 = q11EdgeS001G020082E2LogH4 := by
  have hBridge1 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt2 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge6 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge8 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E2LogH4 = N3.frac (2434193370002211565963220) (21311661895438550272932339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2367962432826505585881371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7358993019522886675761 : Int) * (1 : Int) * (2367962432826505585881371 : Int) = (7358993019522886675761 : Int) * 215269312075136871443761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH5) = N3.frac (7358993019522886675761) (2367962432826505585881371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2367962432826505585881371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21311661895438550272932339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2367962432826505585881371 + (7358993019522886675761 : Int) * 9) * (21311661895438550272932339 : Int) = (2434193370002211565963220 : Int) * 9 * 2367962432826505585881371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH5)) = N3.frac (2434193370002211565963220) (21311661895438550272932339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21311661895438550272932339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21311661895438550272932339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2434193370002211565963220 : Int) * 21311661895438550272932339 = (2434193370002211565963220 : Int) * 21311661895438550272932339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH5)) = q11EdgeS001G020082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 4 1 q11EdgeS001G020082E2LogH5 q11EdgeS001G020082E2LogH4 q11EdgeS001G020082E2LogH5_exact hBridge32
theorem q11EdgeS001G020082E2LogH3_exact : hsum (q11EdgeS001G020082E2LogY ^ 2) 3 3 = q11EdgeS001G020082E2LogH3 := by
  have hBridge1 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt2 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge6 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge8 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E2LogH3 = N3.frac (523682142170563379897468143089194206088504139991) (3568247507540305532150462390691960575985108534317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E2LogH4 = N3.frac (2434193370002211565963220) (21311661895438550272932339) := rfl
  have hInt19 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21311661895438550272932339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509749643934329361735780341527422939426444076331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7358993019522886675761 : Int) * (2434193370002211565963220 : Int) * (509749643934329361735780341527422939426444076331 : Int) = (1990356890890574023098257365967323808865723380 : Int) * 215269312075136871443761 * 21311661895438550272932339 := rfl
  have hBridge23 : ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH4) = N3.frac (1990356890890574023098257365967323808865723380) (509749643934329361735780341527422939426444076331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (509749643934329361735780341527422939426444076331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3568247507540305532150462390691960575985108534317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 509749643934329361735780341527422939426444076331 + (1990356890890574023098257365967323808865723380 : Int) * 7) * (3568247507540305532150462390691960575985108534317 : Int) = (523682142170563379897468143089194206088504139991 : Int) * 7 * 509749643934329361735780341527422939426444076331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH4)) = N3.frac (523682142170563379897468143089194206088504139991) (3568247507540305532150462390691960575985108534317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3568247507540305532150462390691960575985108534317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3568247507540305532150462390691960575985108534317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (523682142170563379897468143089194206088504139991 : Int) * 3568247507540305532150462390691960575985108534317 = (523682142170563379897468143089194206088504139991 : Int) * 3568247507540305532150462390691960575985108534317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH4)) = q11EdgeS001G020082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 3 2 q11EdgeS001G020082E2LogH4 q11EdgeS001G020082E2LogH3 q11EdgeS001G020082E2LogH4_exact hBridge32
theorem q11EdgeS001G020082E2LogH2_exact : hsum (q11EdgeS001G020082E2LogY ^ 2) 2 4 = q11EdgeS001G020082E2LogH2 := by
  have hBridge1 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt2 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge6 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge8 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E2LogH2 = N3.frac (787403052405433177601587856987259830352337097448923530923433151256336992) (3840670931310116692147002327947513628079164099592414474638516252020231185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E2LogH3 = N3.frac (523682142170563379897468143089194206088504139991) (3568247507540305532150462390691960575985108534317) := rfl
  have hInt19 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3568247507540305532150462390691960575985108534317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (768134186262023338429400465589502725615832819918482894927703250404046237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7358993019522886675761 : Int) * (523682142170563379897468143089194206088504139991 : Int) * (768134186262023338429400465589502725615832819918482894927703250404046237 : Int) = (3853773228681967834437478279551420947300855506088127199145980170458151 : Int) * 215269312075136871443761 * 3568247507540305532150462390691960575985108534317 := rfl
  have hBridge23 : ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH3) = N3.frac (3853773228681967834437478279551420947300855506088127199145980170458151) (768134186262023338429400465589502725615832819918482894927703250404046237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (768134186262023338429400465589502725615832819918482894927703250404046237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3840670931310116692147002327947513628079164099592414474638516252020231185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 768134186262023338429400465589502725615832819918482894927703250404046237 + (3853773228681967834437478279551420947300855506088127199145980170458151 : Int) * 5) * (3840670931310116692147002327947513628079164099592414474638516252020231185 : Int) = (787403052405433177601587856987259830352337097448923530923433151256336992 : Int) * 5 * 768134186262023338429400465589502725615832819918482894927703250404046237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH3)) = N3.frac (787403052405433177601587856987259830352337097448923530923433151256336992) (3840670931310116692147002327947513628079164099592414474638516252020231185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3840670931310116692147002327947513628079164099592414474638516252020231185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3840670931310116692147002327947513628079164099592414474638516252020231185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (787403052405433177601587856987259830352337097448923530923433151256336992 : Int) * 3840670931310116692147002327947513628079164099592414474638516252020231185 = (787403052405433177601587856987259830352337097448923530923433151256336992 : Int) * 3840670931310116692147002327947513628079164099592414474638516252020231185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH3)) = q11EdgeS001G020082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 2 3 q11EdgeS001G020082E2LogH3 q11EdgeS001G020082E2LogH2 q11EdgeS001G020082E2LogH3_exact hBridge32
theorem q11EdgeS001G020082E2LogH1_exact : hsum (q11EdgeS001G020082E2LogY ^ 2) 1 5 = q11EdgeS001G020082E2LogH1 := by
  have hBridge1 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt2 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge6 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge8 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E2LogH1 = N3.frac (844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521) (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E2LogH2 = N3.frac (787403052405433177601587856987259830352337097448923530923433151256336992) (3840670931310116692147002327947513628079164099592414474638516252020231185) := rfl
  have hInt19 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3840670931310116692147002327947513628079164099592414474638516252020231185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826778589290104076981839066041564351202763463550401270223219181231890184215404930450271945886785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7358993019522886675761 : Int) * (787403052405433177601587856987259830352337097448923530923433151256336992 : Int) * (826778589290104076981839066041564351202763463550401270223219181231890184215404930450271945886785 : Int) = (5794493566202596476197413631935728860917225179682653327392722322180999450717389598532454050912 : Int) * 215269312075136871443761 * 3840670931310116692147002327947513628079164099592414474638516252020231185 := rfl
  have hBridge23 : ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH2) = N3.frac (5794493566202596476197413631935728860917225179682653327392722322180999450717389598532454050912) (826778589290104076981839066041564351202763463550401270223219181231890184215404930450271945886785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826778589290104076981839066041564351202763463550401270223219181231890184215404930450271945886785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 826778589290104076981839066041564351202763463550401270223219181231890184215404930450271945886785 + (5794493566202596476197413631935728860917225179682653327392722322180999450717389598532454050912 : Int) * 3) * (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 : Int) = (844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521 : Int) * 3 * 826778589290104076981839066041564351202763463550401270223219181231890184215404930450271945886785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH2)) = N3.frac (844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521) (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521 : Int) * 2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 = (844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521 : Int) * 2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH2)) = q11EdgeS001G020082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 1 4 q11EdgeS001G020082E2LogH2 q11EdgeS001G020082E2LogH1 q11EdgeS001G020082E2LogH2_exact hBridge32
theorem q11EdgeS001G020082E2LogH0_exact : hsum (q11EdgeS001G020082E2LogY ^ 2) 0 6 = q11EdgeS001G020082E2LogH0 := by
  have hBridge1 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt2 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge6 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge8 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082E2LogH0 = N3.frac (180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212) (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082E2LogH1 = N3.frac (844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521) (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355) := rfl
  have hInt19 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7358993019522886675761 : Int) * (844162069988711866410431306937371537785515139089449230205397348198433182567557099245869308039521 : Int) * (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) = (2070727593464307044098915582384322586170541829696571838710621559307954222630736179418555982960141392531780482566916827 : Int) * 215269312075136871443761 * 2480335767870312230945517198124693053608290390651203810669657543695670552646214791350815837660355 := rfl
  have hBridge23 : ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH1) = N3.frac (2070727593464307044098915582384322586170541829696571838710621559307954222630736179418555982960141392531780482566916827) (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 + (2070727593464307044098915582384322586170541829696571838710621559307954222630736179418555982960141392531780482566916827 : Int) * 1) * (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) = (180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212 : Int) * 1 * 177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH1)) = N3.frac (180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212) (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212 : Int) * 177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 = (180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212 : Int) * 177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082E2LogY ^ 2) * q11EdgeS001G020082E2LogH1)) = q11EdgeS001G020082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 0 5 q11EdgeS001G020082E2LogH1 q11EdgeS001G020082E2LogH0 q11EdgeS001G020082E2LogH1_exact hBridge32
theorem q11EdgeS001G020082E2LogP0_exact : (q11EdgeS001G020082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082E2LogP0 := by
  have hBridge1 : q11EdgeS001G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082E2LogP1_exact : (q11EdgeS001G020082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082E2LogP1 := by
  have hBridge1 : q11EdgeS001G020082E2LogP1 = N3.frac (7358993019522886675761) (215269312075136871443761) := rfl
  have hBridge2 : q11EdgeS001G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt4 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge8 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge10 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7358993019522886675761 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 1 * 215269312075136871443761 := rfl
  have hBridge15 : (q11EdgeS001G020082E2LogP0 * (q11EdgeS001G020082E2LogY ^ 2)) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7358993019522886675761 : Int) * 215269312075136871443761 = (7358993019522886675761 : Int) * 215269312075136871443761 := rfl
  have hBridge19 : (q11EdgeS001G020082E2LogP0 * (q11EdgeS001G020082E2LogY ^ 2)) = q11EdgeS001G020082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 0 q11EdgeS001G020082E2LogP0 q11EdgeS001G020082E2LogP1 q11EdgeS001G020082E2LogP0_exact hBridge19
theorem q11EdgeS001G020082E2LogP2_exact : (q11EdgeS001G020082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082E2LogP2 := by
  have hBridge1 : q11EdgeS001G020082E2LogP2 = N3.frac (54154778261386573154580041500606389144929121) (46340876721302669248707303775220267220585825121) := rfl
  have hBridge2 : q11EdgeS001G020082E2LogP1 = N3.frac (7358993019522886675761) (215269312075136871443761) := rfl
  have hBridge3 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt4 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge8 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge10 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge9.trans hBridge8
  have hInt11 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46340876721302669248707303775220267220585825121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7358993019522886675761 : Int) * (7358993019522886675761 : Int) * (46340876721302669248707303775220267220585825121 : Int) = (54154778261386573154580041500606389144929121 : Int) * 215269312075136871443761 * 215269312075136871443761 := rfl
  have hBridge15 : (q11EdgeS001G020082E2LogP1 * (q11EdgeS001G020082E2LogY ^ 2)) = N3.frac (54154778261386573154580041500606389144929121) (46340876721302669248707303775220267220585825121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46340876721302669248707303775220267220585825121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46340876721302669248707303775220267220585825121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54154778261386573154580041500606389144929121 : Int) * 46340876721302669248707303775220267220585825121 = (54154778261386573154580041500606389144929121 : Int) * 46340876721302669248707303775220267220585825121 := rfl
  have hBridge19 : (q11EdgeS001G020082E2LogP1 * (q11EdgeS001G020082E2LogY ^ 2)) = q11EdgeS001G020082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 1 q11EdgeS001G020082E2LogP1 q11EdgeS001G020082E2LogP2 q11EdgeS001G020082E2LogP1_exact hBridge19
theorem q11EdgeS001G020082E2LogP3_exact : (q11EdgeS001G020082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082E2LogP3 := by
  have hBridge1 : q11EdgeS001G020082E2LogP3 = N3.frac (398524635199353561086557825663050503076580277574515842329653736081) (9975768652753549849732473579084450982023802856084193440619522732520081) := rfl
  have hBridge2 : q11EdgeS001G020082E2LogP2 = N3.frac (54154778261386573154580041500606389144929121) (46340876721302669248707303775220267220585825121) := rfl
  have hBridge3 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt4 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge8 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge10 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge9.trans hBridge8
  have hInt11 : (46340876721302669248707303775220267220585825121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9975768652753549849732473579084450982023802856084193440619522732520081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54154778261386573154580041500606389144929121 : Int) * (7358993019522886675761 : Int) * (9975768652753549849732473579084450982023802856084193440619522732520081 : Int) = (398524635199353561086557825663050503076580277574515842329653736081 : Int) * 46340876721302669248707303775220267220585825121 * 215269312075136871443761 := rfl
  have hBridge15 : (q11EdgeS001G020082E2LogP2 * (q11EdgeS001G020082E2LogY ^ 2)) = N3.frac (398524635199353561086557825663050503076580277574515842329653736081) (9975768652753549849732473579084450982023802856084193440619522732520081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9975768652753549849732473579084450982023802856084193440619522732520081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9975768652753549849732473579084450982023802856084193440619522732520081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398524635199353561086557825663050503076580277574515842329653736081 : Int) * 9975768652753549849732473579084450982023802856084193440619522732520081 = (398524635199353561086557825663050503076580277574515842329653736081 : Int) * 9975768652753549849732473579084450982023802856084193440619522732520081 := rfl
  have hBridge19 : (q11EdgeS001G020082E2LogP2 * (q11EdgeS001G020082E2LogY ^ 2)) = q11EdgeS001G020082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 2 q11EdgeS001G020082E2LogP2 q11EdgeS001G020082E2LogP3 q11EdgeS001G020082E2LogP2_exact hBridge19
theorem q11EdgeS001G020082E2LogP4_exact : (q11EdgeS001G020082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082E2LogP4 := by
  have hBridge1 : q11EdgeS001G020082E2LogP4 = N3.frac (2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641) (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641) := rfl
  have hBridge2 : q11EdgeS001G020082E2LogP3 = N3.frac (398524635199353561086557825663050503076580277574515842329653736081) (9975768652753549849732473579084450982023802856084193440619522732520081) := rfl
  have hBridge3 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt4 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge8 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge10 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge9.trans hBridge8
  have hInt11 : (9975768652753549849732473579084450982023802856084193440619522732520081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398524635199353561086557825663050503076580277574515842329653736081 : Int) * (7358993019522886675761 : Int) * (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 : Int) = (2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641 : Int) * 9975768652753549849732473579084450982023802856084193440619522732520081 * 215269312075136871443761 := rfl
  have hBridge15 : (q11EdgeS001G020082E2LogP3 * (q11EdgeS001G020082E2LogY ^ 2)) = N3.frac (2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641) (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641 : Int) * 2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 = (2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641 : Int) * 2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 := rfl
  have hBridge19 : (q11EdgeS001G020082E2LogP3 * (q11EdgeS001G020082E2LogY ^ 2)) = q11EdgeS001G020082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 3 q11EdgeS001G020082E2LogP3 q11EdgeS001G020082E2LogP4 q11EdgeS001G020082E2LogP3_exact hBridge19
theorem q11EdgeS001G020082E2LogP5_exact : (q11EdgeS001G020082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082E2LogP5 := by
  have hBridge1 : q11EdgeS001G020082E2LogP5 = N3.frac (21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801) (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801) := rfl
  have hBridge2 : q11EdgeS001G020082E2LogP4 = N3.frac (2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641) (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641) := rfl
  have hBridge3 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt4 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge8 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge10 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge9.trans hBridge8
  have hInt11 : (2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2932740008539947751057024286886875367028044938304316100561619785272130870512588113832641 : Int) * (7358993019522886675761 : Int) * (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 : Int) = (21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801 : Int) * 2147476855298971628524257314393673639487697307923120182397971899303610868091960858312394664641 * 215269312075136871443761 := rfl
  have hBridge15 : (q11EdgeS001G020082E2LogP4 * (q11EdgeS001G020082E2LogY ^ 2)) = N3.frac (21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801) (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801 : Int) * 462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 = (21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801 : Int) * 462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 := rfl
  have hBridge19 : (q11EdgeS001G020082E2LogP4 * (q11EdgeS001G020082E2LogY ^ 2)) = q11EdgeS001G020082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 4 q11EdgeS001G020082E2LogP4 q11EdgeS001G020082E2LogP5 q11EdgeS001G020082E2LogP4_exact hBridge19
theorem q11EdgeS001G020082E2LogP6_exact : (q11EdgeS001G020082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082E2LogP6 := by
  have hBridge1 : q11EdgeS001G020082E2LogP6 = N3.frac (158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561) (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561) := rfl
  have hBridge2 : q11EdgeS001G020082E2LogP5 = N3.frac (21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801) (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801) := rfl
  have hBridge3 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hInt4 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge8 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge10 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge9.trans hBridge8
  have hInt11 : (462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21582013250920966556590131628836804472001365322325359085451128161171105646019080018956056790279729713585314801 : Int) * (7358993019522886675761 : Int) * (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 : Int) = (158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561 : Int) * 462285865337487869184987421849907812573009481499800857203292725082026211210585974336732022113163115055785647086754801 * 215269312075136871443761 := rfl
  have hBridge15 : (q11EdgeS001G020082E2LogP5 * (q11EdgeS001G020082E2LogY ^ 2)) = N3.frac (158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561) (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561 : Int) * 99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 = (158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561 : Int) * 99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 := rfl
  have hBridge19 : (q11EdgeS001G020082E2LogP5 * (q11EdgeS001G020082E2LogY ^ 2)) = q11EdgeS001G020082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2LogY ^ 2) 5 q11EdgeS001G020082E2LogP5 q11EdgeS001G020082E2LogP6 q11EdgeS001G020082E2LogP5_exact hBridge19
def q11EdgeS001G020082E2LogPositive : QI := ⟨((-1935559009541 : Rat) / 1099511627776), ((-967779504097 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082E2LogPositive_exact : logPos q11EdgeS001G020082E2LogArgument q11EdgeS001G020082E2LogK = q11EdgeS001G020082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082E2LogArgument q11EdgeS001G020082E2LogK q11EdgeS001G020082E2LogDown q11EdgeS001G020082E2LogUp q11EdgeS001G020082E2LogY q11EdgeS001G020082E2LogH0 q11EdgeS001G020082E2LogP6 q11EdgeS001G020082E2LogPositive
    q11EdgeS001G020082E2LogDown_exact q11EdgeS001G020082E2LogUp_exact q11EdgeS001G020082E2LogY_exact q11EdgeS001G020082E2LogH0_exact q11EdgeS001G020082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E2LogDown = N3.frac (189093333625) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G020082E2LogUp = N3.frac (756373334501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082E2LogY = N3.frac (-85784573319) (463971240569) := rfl
  have hBridge7 : q11EdgeS001G020082E2LogH0 = N3.frac (180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212) (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385) := rfl
  have hBridge8 : q11EdgeS001G020082E2LogP6 = N3.frac (158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561) (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (189093333625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189093333624 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (463971240569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463971240568 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-85784573319 : Int) * 1 < (0 : Int) * 463971240569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85784573318 rfl
  have hBridge16 : q11EdgeS001G020082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082E2LogY) = N3.frac (85784573319) (463971240569) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-85784573319) (463971240569))
  have hInt18 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-85784573319 : Int) * (180050785748397136680319072994598830426779192207119901861978320715888045538706336299060384496527940689009254610967515212 : Int) * (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 : Int) = (-15445579831176934458282495781619276259737687674915270655102963871840594610710764558656616664650732028968397779644081630231061828628 : Int) * 463971240569 * 177980058154932829636220157412214507840608650377423330023267699156580091316075600119641828513567799296477474128400598385 := rfl
  have hBridge22 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0) = N3.frac (-15445579831176934458282495781619276259737687674915270655102963871840594610710764558656616664650732028968397779644081630231061828628) (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15445579831176934458282495781619276259737687674915270655102963871840594610710764558656616664650732028968397779644081630231061828628 : Int) * (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 : Int) = (-30891159662353868916564991563238552519475375349830541310205927743681189221421529117313233329301464057936795559288163260462123657256 : Int) * 1 * 82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) = N3.frac (-30891159662353868916564991563238552519475375349830541310205927743681189221421529117313233329301464057936795559288163260462123657256) (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46172543516561662012413947106243437764879801034563207639951817804623521211584780346010098113530695624294635973147649013740802379679221117626148737933209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85784573319 : Int) * (158821884860777835375683164075413612014505929342995735068547125894394652856787827068271864721727467420087300488714576116161601238561 : Int) * (46172543516561662012413947106243437764879801034563207639951817804623521211584780346010098113530695624294635973147649013740802379679221117626148737933209 : Int) = (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959 : Int) * 463971240569 * 99515960213260375041928878409329651445575008834666190975601753116219280506386580637791544429838596986564241110704611393046427828233068246561 := rfl
  have hBridge32 : ((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) = N3.frac (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959) (46172543516561662012413947106243437764879801034563207639951817804623521211584780346010098113530695624294635973147649013740802379679221117626148737933209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (463971240569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-85784573319 : Int) * (-85784573319 : Int) * (215269312075136871443761 : Int) = (7358993019522886675761 : Int) * 463971240569 * 463971240569 := rfl
  have hBridge37 : (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) = N3.frac (7358993019522886675761) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082E2LogY ^ 2) = (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogY) := pow_two q11EdgeS001G020082E2LogY
  have hBridge39 : (q11EdgeS001G020082E2LogY ^ 2) = N3.frac (7358993019522886675761) (215269312075136871443761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 215269312075136871443761 - (7358993019522886675761 : Int) * 1) * (215269312075136871443761 : Int) = (207910319055613984768000 : Int) * 1 * 215269312075136871443761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2)) = N3.frac (207910319055613984768000) (215269312075136871443761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (46172543516561662012413947106243437764879801034563207639951817804623521211584780346010098113530695624294635973147649013740802379679221117626148737933209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (215269312075136871443761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (44594132631347344359671062960589767565826961138523764659992396492287789297804491086779022449414956671349152406151546712643854329945762608277820014592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207910319055613984768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959 : Int) * 215269312075136871443761 * (44594132631347344359671062960589767565826961138523764659992396492287789297804491086779022449414956671349152406151546712643854329945762608277820014592000 : Int) = (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959 : Int) * 46172543516561662012413947106243437764879801034563207639951817804623521211584780346010098113530695624294635973147649013740802379679221117626148737933209 * (207910319055613984768000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))) = N3.frac (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959) (44594132631347344359671062960589767565826961138523764659992396492287789297804491086779022449414956671349152406151546712643854329945762608277820014592000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (44594132631347344359671062960589767565826961138523764659992396492287789297804491086779022449414956671349152406151546712643854329945762608277820014592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959 : Int) * (22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 : Int) = (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959 : Int) * 1 * 44594132631347344359671062960589767565826961138523764659992396492287789297804491086779022449414956671349152406151546712643854329945762608277820014592000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2)))) = N3.frac (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959) (22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G020082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G020082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G020082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G020082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((756373334501 : Int) * 274877906944 - (189093333625 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G020082E2LogUp - q11EdgeS001G020082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (756373334500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (189093333625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (756373334500 : Int) = (1 : Int) * 1099511627776 * (189093333625 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082E2LogUp - q11EdgeS001G020082E2LogDown) / q11EdgeS001G020082E2LogDown) = N3.frac (1) (756373334500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30891159662353868916564991563238552519475375349830541310205927743681189221421529117313233329301464057936795559288163260462123657256 : Int) * 22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 - (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959 : Int) * 82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065) * (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) = (-91751298169839224752301693717665879154644575299005834885902545170537077587403008723927713509813839189351462598832460168671866234303573799313373841187949 : Int) * 82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 * 22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) = N3.frac (-91751298169839224752301693717665879154644575299005834885902545170537077587403008723927713509813839189351462598832460168671866234303573799313373841187949) (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-91751298169839224752301693717665879154644575299005834885902545170537077587403008723927713509813839189351462598832460168671866234303573799313373841187949 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000) * (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 : Int) = (-1647051118858797297931686168001359282160528505420856486926516260934685499966047928287923610495341257783200531281511387884418645002289958781266539050373361107290412389 : Int) * 245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) + ((q11EdgeS001G020082E2LogK : Rat) * L2.hi)) = N3.frac (-1647051118858797297931686168001359282160528505420856486926516260934685499966047928287923610495341257783200531281511387884418645002289958781266539050373361107290412389) (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30891159662353868916564991563238552519475375349830541310205927743681189221421529117313233329301464057936795559288163260462123657256 : Int) * 22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 + (13624467626501172326155404298341225845109003187284451134092080412094421549114668157964860597845879461234662802154920086900871142301777314553959 : Int) * 82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065) * (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) = (-91751297870100936969275902542246984591137606706607764765644620220511308521325734643405014034586906036742114451669878521263624322484408668674272921000851 : Int) * 82577628378686950173182595410549625916346972831645892500578618012864739947326900080101383999383609087877859103117627628490387881065 * 22297066315673672179835531480294883782913480569261882329996198246143894648902245543389511224707478335674576203075773356321927164972881304138910007296000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) = N3.frac (-91751297870100936969275902542246984591137606706607764765644620220511308521325734643405014034586906036742114451669878521263624322484408668674272921000851) (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (756373334500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-91751297870100936969275902542246984591137606706607764765644620220511308521325734643405014034586906036742114451669878521263624322484408668674272921000851 : Int) * 756373334500 + (1 : Int) * 245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000) * (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) = (-91751297869776668888574003612495395303343585827343084280981287994552253138064358126517869990275961831355426190923927623078128457519405465200417915149203 : Int) * 245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 * 756373334500 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) + ((q11EdgeS001G020082E2LogUp - q11EdgeS001G020082E2LogDown) / q11EdgeS001G020082E2LogDown)) = N3.frac (-91751297869776668888574003612495395303343585827343084280981287994552253138064358126517869990275961831355426190923927623078128457519405465200417915149203) (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-91751297869776668888574003612495395303343585827343084280981287994552253138064358126517869990275961831355426190923927623078128457519405465200417915149203 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000) * (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 : Int) = (-1647051117714149486560004094163639156430939534610045489733578967887701453561787037484300375930316970521426065129884430681588984764970640589921178013431262914346625691 : Int) * 245267729472410393978190846283243721612048286261880705629958180707582841137924700977284623471782261692420338233833506919541198814701694345528010080256000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) + ((q11EdgeS001G020082E2LogUp - q11EdgeS001G020082E2LogDown) / q11EdgeS001G020082E2LogDown)) + ((q11EdgeS001G020082E2LogK : Rat) * L2.lo)) = N3.frac (-1647051117714149486560004094163639156430939534610045489733578967887701453561787037484300375930316970521426065129884430681588984764970640589921178013431262914346625691) (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1935559009541 : Int) * 935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 ≤ (-1647051118858797297931686168001359282160528505420856486926516260934685499966047928287923610495341257783200531281511387884418645002289958781266539050373361107290412389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 838328798093074258167812849962166847148456363828967449057936299919489669881019768502857731644571498147126114018457617575057818761693826717793652374868893412293083136 rfl
  have hInt115 : (-1647051118858797297931686168001359282160528505420856486926516260934685499966047928287923610495341257783200531281511387884418645002289958781266539050373361107290412389 : Int) * 1099511627776 < ((-1935559009541 : Int)+1) * 935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97293338871381895618620737238927671940472950829696131378610715108826221910990351802335686750593989876327935030284703132420509236283217752146571625131106587706916863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) + ((q11EdgeS001G020082E2LogK : Rat) * L2.hi))) = N3.frac (-1935559009541) 1099511627776 := root129_rdn_cert (-1935559009541 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1935559008194 : Int)-1) * 935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 < (-1647051117714149486560004094163639156430939534610045489733578967887701453561787037484300375930316970521426065129884430681588984764970640589921178013431262914346625691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44510755449051618099283186944693057060948895556037990250209781258311107502969232916637975919689719146746239216421466097214340741218119292865801959319922995609206783 rfl
  have hInt119 : (-1647051117714149486560004094163639156430939534610045489733578967887701453561787037484300375930316970521426065129884430681588984764970640589921178013431262914346625691 : Int) * 1099511627776 ≤ (-1935559008194 : Int) * 935622136964456153786433587201094519088929314658663580436547015028315891792010120305193418395165488023454049048742320707478327997977044469940224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891111381515404535687150400256401462027980419102625590186337233770004784289040887388555442475475768876707809832320854610263987256758925177074422040680077004390793216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) + ((q11EdgeS001G020082E2LogUp - q11EdgeS001G020082E2LogDown) / q11EdgeS001G020082E2LogDown)) + ((q11EdgeS001G020082E2LogK : Rat) * L2.lo))) = N3.frac (-1935559008194) 1099511627776 := root129_rup_cert (-1935559008194 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082E2LogPositive.lo = N3.frac (-1935559009541) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G020082E2LogPositive.hi = N3.frac (-967779504097) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1935559009541 : Int) * 1099511627776 = (-1935559009541 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) + ((q11EdgeS001G020082E2LogK : Rat) * L2.hi))) = q11EdgeS001G020082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1935559008194 : Int) * 549755813888 = (-967779504097 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082E2LogY * q11EdgeS001G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082E2LogY) * q11EdgeS001G020082E2LogP6) / ((1 : Rat) - (q11EdgeS001G020082E2LogY ^ 2))))) + ((q11EdgeS001G020082E2LogUp - q11EdgeS001G020082E2LogDown) / q11EdgeS001G020082E2LogDown)) + ((q11EdgeS001G020082E2LogK : Rat) * L2.lo))) = q11EdgeS001G020082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082E2LogValue : QI := ⟨((-1935559009541 : Rat) / 1099511627776), ((-967779504097 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082E2LogValue_exact : logI q11EdgeS001G020082E2LogArgument = q11EdgeS001G020082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082E2LogArgument q11EdgeS001G020082E2LogK q11EdgeS001G020082E2LogPositive q11EdgeS001G020082E2LogValue q11EdgeS001G020082E2LogK_exact q11EdgeS001G020082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E2LogArgument = N3.frac (4318046795774053118051743475682904590544081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (4318046795774053118051743475682904590544081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4318046795774053118051743475682904590544080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082E2LogPositive.lo = N3.frac (-1935559009541) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082E2LogPositive.hi = N3.frac (-967779504097) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G020082E2LogValue.lo = N3.frac (-1935559009541) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082E2LogValue.hi = N3.frac (-967779504097) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1935559009541 : Int) * 1099511627776 = (-1935559009541 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082E2LogPositive.lo = q11EdgeS001G020082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-967779504097 : Int) * 549755813888 = (-967779504097 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G020082E2LogPositive.hi = q11EdgeS001G020082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082E2AtanMagnitude : Rat := ((2008817343553097223241 : Rat) / 531695096850000000000)
def q11EdgeS001G020082E2AtanReduced : Rat := ((531695096850000000000 : Rat) / 2008817343553097223241)
def q11EdgeS001G020082E2AtanRatio : Rat := ((117963043846902776759 : Rat) / 8566964471062388892964)
def q11EdgeS001G020082E2AtanDown : Rat := ((3784938609 : Rat) / 274877906944)
def q11EdgeS001G020082E2AtanUp : Rat := ((15139754437 : Rat) / 1099511627776)
def q11EdgeS001G020082E2AtanIndex : Nat := 1
theorem q11EdgeS001G020082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082E2AtanArgument = q11EdgeS001G020082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082E2AtanArgument = N3.frac (2008817343553097223241) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (2008817343553097223241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008817343553097223241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082E2AtanMagnitude = N3.frac (2008817343553097223241) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2008817343553097223241 : Int) * 531695096850000000000 = (2008817343553097223241 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082E2AtanArgument = q11EdgeS001G020082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082E2AtanMagnitude = q11EdgeS001G020082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G020082E2AtanMagnitude = N3.frac (2008817343553097223241) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (2008817343553097223241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477122246703097223240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (2008817343553097223241 : Int) = (531695096850000000000 : Int) * 1 * (2008817343553097223241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082E2AtanMagnitude) = N3.frac (531695096850000000000) (2008817343553097223241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082E2AtanReduced = N3.frac (531695096850000000000) (2008817343553097223241) := rfl
  have hInt14 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 2008817343553097223241 = (531695096850000000000 : Int) * 2008817343553097223241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082E2AtanMagnitude) = q11EdgeS001G020082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082E2AtanIndex_exact : atIdx q11EdgeS001G020082E2AtanReduced = q11EdgeS001G020082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G020082E2AtanReduced = N3.frac (531695096850000000000) (2008817343553097223241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2008817343553097223241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2008817343553097223240 rfl
  have hInt12 : (1 : Int) * 2008817343553097223241 ≤ (531695096850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2244743431246902776759 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G020082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2008817343553097223241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2008817343553097223240 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (531695096850000000000 : Int) * 8 < (3 : Int) * 2008817343553097223241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1772891255859291669722 rfl
  have hBridge25 : q11EdgeS001G020082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G020082E2AtanIndex]
theorem q11EdgeS001G020082E2AtanRatio_exact : (q11EdgeS001G020082E2AtanReduced - (q11EdgeS001G020082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082E2AtanReduced * ((q11EdgeS001G020082E2AtanIndex : Rat) / 4)) = q11EdgeS001G020082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G020082E2AtanReduced = N3.frac (531695096850000000000) (2008817343553097223241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G020082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G020082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G020082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8035269374212388892964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 4 - (1 : Int) * 2008817343553097223241) * (8035269374212388892964 : Int) = (117963043846902776759 : Int) * 2008817343553097223241 * 4 := rfl
  have hBridge16 : (q11EdgeS001G020082E2AtanReduced - ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (117963043846902776759) (8035269374212388892964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (1 : Int) * (2008817343553097223241 : Int) = (132923774212500000000 : Int) * 2008817343553097223241 * 4 := rfl
  have hBridge22 : (q11EdgeS001G020082E2AtanReduced * ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (132923774212500000000) (2008817343553097223241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2008817343553097223241 + (132923774212500000000 : Int) * 1) * (2008817343553097223241 : Int) = (2141741117765597223241 : Int) * 1 * 2008817343553097223241 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082E2AtanReduced * ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2141741117765597223241) (2008817343553097223241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8035269374212388892964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2008817343553097223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8566964471062388892964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2141741117765597223241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (117963043846902776759 : Int) * 2008817343553097223241 * (8566964471062388892964 : Int) = (117963043846902776759 : Int) * 8035269374212388892964 * (2141741117765597223241 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082E2AtanReduced - ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082E2AtanReduced * ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117963043846902776759) (8566964471062388892964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082E2AtanRatio = N3.frac (117963043846902776759) (8566964471062388892964) := rfl
  have hInt35 : (8566964471062388892964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8566964471062388892964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (117963043846902776759 : Int) * 8566964471062388892964 = (117963043846902776759 : Int) * 8566964471062388892964 := rfl
  have hBridge38 : ((q11EdgeS001G020082E2AtanReduced - ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082E2AtanReduced * ((q11EdgeS001G020082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082E2AtanDown_exact : rdn q11EdgeS001G020082E2AtanRatio = q11EdgeS001G020082E2AtanDown := by
  have hBridge1 : q11EdgeS001G020082E2AtanRatio = N3.frac (117963043846902776759) (8566964471062388892964) := rfl
  have hInt2 : 0 < (8566964471062388892964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15139754436 : Int) * 8566964471062388892964 ≤ (117963043846902776759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3698537135293583469680 rfl
  have hInt4 : (117963043846902776759 : Int) * 1099511627776 < ((15139754436 : Int)+1) * 8566964471062388892964 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4868427335768805423283 rfl
  have hBridge5 : (rdn q11EdgeS001G020082E2AtanRatio) = N3.frac (15139754436) 1099511627776 := root129_rdn_cert (15139754436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15139754436 : Int) * 274877906944 = (3784938609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082E2AtanRatio) = q11EdgeS001G020082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082E2AtanUp_exact : rup q11EdgeS001G020082E2AtanRatio = q11EdgeS001G020082E2AtanUp := by
  have hBridge1 : q11EdgeS001G020082E2AtanRatio = N3.frac (117963043846902776759) (8566964471062388892964) := rfl
  have hInt2 : 0 < (8566964471062388892964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15139754437 : Int)-1) * 8566964471062388892964 < (117963043846902776759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3698537135293583469679 rfl
  have hInt4 : (117963043846902776759 : Int) * 1099511627776 ≤ (15139754437 : Int) * 8566964471062388892964 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4868427335768805423284 rfl
  have hBridge5 : (rup q11EdgeS001G020082E2AtanRatio) = N3.frac (15139754437) 1099511627776 := root129_rup_cert (15139754437 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082E2AtanUp = N3.frac (15139754437) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15139754437 : Int) * 1099511627776 = (15139754437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082E2AtanRatio) = q11EdgeS001G020082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082E2AtanH0 : Rat := ((948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G020082E2AtanH1 : Rat := ((12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G020082E2AtanH2 : Rat := ((33210156747336821087161735920656029285117402886271782970989789220765437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G020082E2AtanH3 : Rat := ((62789639178334531938852198252686289997280740935 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G020082E2AtanH4 : Rat := ((831007569142592467916567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G020082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082E2AtanP1 : Rat := ((14325760273898854881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G020082E2AtanP2 : Rat := ((205227407425218593620651825123097524161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G020082E2AtanP3 : Rat := ((2940038640407451403710798524081292201743766091384130279841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G020082E2AtanP4 : Rat := ((42118288758476667934717083800386562412023611133679882008165488104567978753921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G020082E2AtanP5 : Rat := ((603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G020082E2AtanP6 : Rat := ((8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G020082E2AtanH6_exact : hsum (-q11EdgeS001G020082E2AtanDown ^ 2) 6 0 = q11EdgeS001G020082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge8 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (-14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082E2AtanH5_exact : hsum (-q11EdgeS001G020082E2AtanDown ^ 2) 5 1 = q11EdgeS001G020082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge8 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (-14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14325760273898854881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH6)) = q11EdgeS001G020082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E2AtanDown ^ 2) 5 0 q11EdgeS001G020082E2AtanH6 q11EdgeS001G020082E2AtanH5 q11EdgeS001G020082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d21cdc04b889e64e : q11EdgeS001G020082E2AtanH4 = N3.frac (831007569142592467916567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanH4_exact : hsum (-q11EdgeS001G020082E2AtanDown ^ 2) 4 2 = q11EdgeS001G020082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge8 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (-14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E2AtanH4 = N3.frac (831007569142592467916567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d21cdc04b889e64e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14325760273898854881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-14325760273898854881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH5) = N3.frac (-14325760273898854881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-14325760273898854881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831007569142592467916567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH5)) = N3.frac (831007569142592467916567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831007569142592467916567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831007569142592467916567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH5)) = q11EdgeS001G020082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E2AtanDown ^ 2) 4 1 q11EdgeS001G020082E2AtanH5 q11EdgeS001G020082E2AtanH4 q11EdgeS001G020082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_670273a29a810827 : q11EdgeS001G020082E2AtanH3 = N3.frac (62789639178334531938852198252686289997280740935) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanH3_exact : hsum (-q11EdgeS001G020082E2AtanDown ^ 2) 3 3 = q11EdgeS001G020082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge8 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (-14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E2AtanH3 = N3.frac (62789639178334531938852198252686289997280740935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_670273a29a810827
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E2AtanH4 = N3.frac (831007569142592467916567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d21cdc04b889e64e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14325760273898854881 : Int) * (831007569142592467916567 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-1322757246814689673197771870213714794301503 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH4) = N3.frac (-1322757246814689673197771870213714794301503) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-1322757246814689673197771870213714794301503 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62789639178334531938852198252686289997280740935 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH4)) = N3.frac (62789639178334531938852198252686289997280740935) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62789639178334531938852198252686289997280740935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62789639178334531938852198252686289997280740935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH4)) = q11EdgeS001G020082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E2AtanDown ^ 2) 3 2 q11EdgeS001G020082E2AtanH4 q11EdgeS001G020082E2AtanH3 q11EdgeS001G020082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f144bb5e1934215f : q11EdgeS001G020082E2AtanH2 = N3.frac (33210156747336821087161735920656029285117402886271782970989789220765437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanH2_exact : hsum (-q11EdgeS001G020082E2AtanDown ^ 2) 2 4 = q11EdgeS001G020082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge8 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (-14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E2AtanH2 = N3.frac (33210156747336821087161735920656029285117402886271782970989789220765437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f144bb5e1934215f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E2AtanH3 = N3.frac (62789639178334531938852198252686289997280740935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_670273a29a810827
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14325760273898854881 : Int) * (62789639178334531938852198252686289997280740935 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-899509318553427973605333310431140960711808459640465145971721253735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH3) = N3.frac (-899509318553427973605333310431140960711808459640465145971721253735) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-899509318553427973605333310431140960711808459640465145971721253735 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33210156747336821087161735920656029285117402886271782970989789220765437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH3)) = N3.frac (33210156747336821087161735920656029285117402886271782970989789220765437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33210156747336821087161735920656029285117402886271782970989789220765437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33210156747336821087161735920656029285117402886271782970989789220765437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH3)) = q11EdgeS001G020082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E2AtanDown ^ 2) 2 3 q11EdgeS001G020082E2AtanH3 q11EdgeS001G020082E2AtanH2 q11EdgeS001G020082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_89b801c00dadaa47 : q11EdgeS001G020082E2AtanH1 = N3.frac (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanH1_exact : hsum (-q11EdgeS001G020082E2AtanDown ^ 2) 1 5 = q11EdgeS001G020082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge8 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (-14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E2AtanH1 = N3.frac (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_89b801c00dadaa47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E2AtanH2 = N3.frac (33210156747336821087161735920656029285117402886271782970989789220765437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f144bb5e1934215f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14325760273898854881 : Int) * (33210156747336821087161735920656029285117402886271782970989789220765437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-475760744220951841571689052163070277199374181054094563809052313923531977468330500603547997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH2) = N3.frac (-475760744220951841571689052163070277199374181054094563809052313923531977468330500603547997) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-475760744220951841571689052163070277199374181054094563809052313923531977468330500603547997 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH2)) = N3.frac (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH2)) = q11EdgeS001G020082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E2AtanDown ^ 2) 1 4 q11EdgeS001G020082E2AtanH2 q11EdgeS001G020082E2AtanH1 q11EdgeS001G020082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d26e84eb95096a9 : q11EdgeS001G020082E2AtanH0 = N3.frac (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanH0_exact : hsum (-q11EdgeS001G020082E2AtanDown ^ 2) 0 6 = q11EdgeS001G020082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge8 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (-14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082E2AtanH0 = N3.frac (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d26e84eb95096a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082E2AtanH1 = N3.frac (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_89b801c00dadaa47
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14325760273898854881 : Int) * (12546714331987771435888910373445280261245447182439005020227198011081218210609749118587917192169 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-59913740581715941525293793818873705256281303899179302234460450616155550093070378701865402983605521365980640208963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH1) = N3.frac (-59913740581715941525293793818873705256281303899179302234460450616155550093070378701865402983605521365980640208963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-59913740581715941525293793818873705256281303899179302234460450616155550093070378701865402983605521365980640208963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH1)) = N3.frac (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082E2AtanDown ^ 2)) * q11EdgeS001G020082E2AtanH1)) = q11EdgeS001G020082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082E2AtanDown ^ 2) 0 5 q11EdgeS001G020082E2AtanH1 q11EdgeS001G020082E2AtanH0 q11EdgeS001G020082E2AtanH1_exact hBridge33
theorem q11EdgeS001G020082E2AtanP0_exact : (q11EdgeS001G020082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b3284a57635a5605 : q11EdgeS001G020082E2AtanP1 = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanP1_exact : (q11EdgeS001G020082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G020082E2AtanP1 = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b3284a57635a5605
  have hBridge2 : q11EdgeS001G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge10 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14325760273898854881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E2AtanP0 * (q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14325760273898854881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (14325760273898854881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E2AtanP0 * (q11EdgeS001G020082E2AtanDown ^ 2)) = q11EdgeS001G020082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2AtanDown ^ 2) 0 q11EdgeS001G020082E2AtanP0 q11EdgeS001G020082E2AtanP1 q11EdgeS001G020082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_341ea33ec536291a : q11EdgeS001G020082E2AtanP2 = N3.frac (205227407425218593620651825123097524161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanP2_exact : (q11EdgeS001G020082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G020082E2AtanP2 = N3.frac (205227407425218593620651825123097524161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_341ea33ec536291a
  have hBridge2 : q11EdgeS001G020082E2AtanP1 = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b3284a57635a5605
  have hBridge3 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge10 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14325760273898854881 : Int) * (14325760273898854881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (205227407425218593620651825123097524161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E2AtanP1 * (q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (205227407425218593620651825123097524161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205227407425218593620651825123097524161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (205227407425218593620651825123097524161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E2AtanP1 * (q11EdgeS001G020082E2AtanDown ^ 2)) = q11EdgeS001G020082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2AtanDown ^ 2) 1 q11EdgeS001G020082E2AtanP1 q11EdgeS001G020082E2AtanP2 q11EdgeS001G020082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94401907fb0b9b4d : q11EdgeS001G020082E2AtanP3 = N3.frac (2940038640407451403710798524081292201743766091384130279841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanP3_exact : (q11EdgeS001G020082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G020082E2AtanP3 = N3.frac (2940038640407451403710798524081292201743766091384130279841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94401907fb0b9b4d
  have hBridge2 : q11EdgeS001G020082E2AtanP2 = N3.frac (205227407425218593620651825123097524161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_341ea33ec536291a
  have hBridge3 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge10 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205227407425218593620651825123097524161 : Int) * (14325760273898854881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2940038640407451403710798524081292201743766091384130279841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E2AtanP2 * (q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (2940038640407451403710798524081292201743766091384130279841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2940038640407451403710798524081292201743766091384130279841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2940038640407451403710798524081292201743766091384130279841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E2AtanP2 * (q11EdgeS001G020082E2AtanDown ^ 2)) = q11EdgeS001G020082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2AtanDown ^ 2) 2 q11EdgeS001G020082E2AtanP2 q11EdgeS001G020082E2AtanP3 q11EdgeS001G020082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_605c8be0c7689c17 : q11EdgeS001G020082E2AtanP4 = N3.frac (42118288758476667934717083800386562412023611133679882008165488104567978753921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanP4_exact : (q11EdgeS001G020082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G020082E2AtanP4 = N3.frac (42118288758476667934717083800386562412023611133679882008165488104567978753921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_605c8be0c7689c17
  have hBridge2 : q11EdgeS001G020082E2AtanP3 = N3.frac (2940038640407451403710798524081292201743766091384130279841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94401907fb0b9b4d
  have hBridge3 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge10 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2940038640407451403710798524081292201743766091384130279841 : Int) * (14325760273898854881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (42118288758476667934717083800386562412023611133679882008165488104567978753921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E2AtanP3 * (q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (42118288758476667934717083800386562412023611133679882008165488104567978753921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42118288758476667934717083800386562412023611133679882008165488104567978753921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (42118288758476667934717083800386562412023611133679882008165488104567978753921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E2AtanP3 * (q11EdgeS001G020082E2AtanDown ^ 2)) = q11EdgeS001G020082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2AtanDown ^ 2) 3 q11EdgeS001G020082E2AtanP3 q11EdgeS001G020082E2AtanP4 q11EdgeS001G020082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_20a545f329187439 : q11EdgeS001G020082E2AtanP5 = N3.frac (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanP5_exact : (q11EdgeS001G020082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G020082E2AtanP5 = N3.frac (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_20a545f329187439
  have hBridge2 : q11EdgeS001G020082E2AtanP4 = N3.frac (42118288758476667934717083800386562412023611133679882008165488104567978753921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_605c8be0c7689c17
  have hBridge3 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge10 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42118288758476667934717083800386562412023611133679882008165488104567978753921 : Int) * (14325760273898854881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E2AtanP4 * (q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E2AtanP4 * (q11EdgeS001G020082E2AtanDown ^ 2)) = q11EdgeS001G020082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2AtanDown ^ 2) 4 q11EdgeS001G020082E2AtanP4 q11EdgeS001G020082E2AtanP5 q11EdgeS001G020082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ff4681314fd64478 : q11EdgeS001G020082E2AtanP6 = N3.frac (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanP6_exact : (q11EdgeS001G020082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G020082E2AtanP6 = N3.frac (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ff4681314fd64478
  have hBridge2 : q11EdgeS001G020082E2AtanP5 = N3.frac (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_20a545f329187439
  have hBridge3 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3784938609 : Int) * (3784938609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14325760273898854881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082E2AtanDown ^ 2) = (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanDown) := pow_two q11EdgeS001G020082E2AtanDown
  have hBridge10 : (q11EdgeS001G020082E2AtanDown ^ 2) = N3.frac (14325760273898854881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (603376507900785770926507139699726317973266397227730301926658716532617650699367870879699188738401 : Int) * (14325760273898854881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082E2AtanP5 * (q11EdgeS001G020082E2AtanDown ^ 2)) = N3.frac (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082E2AtanP5 * (q11EdgeS001G020082E2AtanDown ^ 2)) = q11EdgeS001G020082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082E2AtanDown ^ 2) 5 q11EdgeS001G020082E2AtanP5 q11EdgeS001G020082E2AtanP6 q11EdgeS001G020082E2AtanP5_exact hBridge19
def q11EdgeS001G020082E2AtanSeries : QI := ⟨((3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799 : Rat) / (5005 * 2 ^ 494)), ((3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G020082E2AtanShifted : QI := ⟨((6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799 : Rat) / (477313995361328125 * 2 ^ 494)), ((6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS001G020082E2AtanPositive : QI := ⟨((32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327 : Rat) / (477313995361328125 * 2 ^ 494)), ((32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS001G020082E2AtanValue : QI := ⟨((1442613139799 : Rat) / 1099511627776), ((1442613139801 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e1e65f7c98ef0510 : q11EdgeS001G020082E2AtanSeries.lo = N3.frac (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5aceede5b5d03e9 : q11EdgeS001G020082E2AtanSeries.hi = N3.frac (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanSeries_exact : atser q11EdgeS001G020082E2AtanRatio = q11EdgeS001G020082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082E2AtanRatio q11EdgeS001G020082E2AtanDown q11EdgeS001G020082E2AtanUp q11EdgeS001G020082E2AtanH0 q11EdgeS001G020082E2AtanP6 q11EdgeS001G020082E2AtanSeries
    q11EdgeS001G020082E2AtanDown_exact q11EdgeS001G020082E2AtanUp_exact q11EdgeS001G020082E2AtanH0_exact q11EdgeS001G020082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E2AtanDown = N3.frac (3784938609) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G020082E2AtanUp = N3.frac (15139754437) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082E2AtanH0 = N3.frac (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d26e84eb95096a9
  have hBridge7 : q11EdgeS001G020082E2AtanP6 = N3.frac (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ff4681314fd64478
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3784938609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3784938609 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3784938609 : Int) * (948050860360160440103939108615886833479474944891675631145271349589046524576558559958453916355184677085543505376548797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (3588314304672838895183831105185314626811218527968650419026180418841118474367083869936193663959995041626271209248898624937803373 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanH0) = N3.frac (3588314304672838895183831105185314626811218527968650419026180418841118474367083869936193663959995041626271209248898624937803373) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3784938609 : Int) * (8643827207088895341829990738493839269794433504725284621960653051370523140464133681898868074573709414952724970985281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (32716355325635398474452584660237754760885318865317913704172845012985953398870629752356350208851523981001370652440594827614129 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanP6) = N3.frac (32716355325635398474452584660237754760885318865317913704172845012985953398870629752356350208851523981001370652440594827614129) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (32716355325635398474452584660237754760885318865317913704172845012985953398870629752356350208851523981001370652440594827614129 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (32716355325635398474452584660237754760885318865317913704172845012985953398870629752356350208851523981001370652440594827614129 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanP6) / (13 : Rat)) = N3.frac (32716355325635398474452584660237754760885318865317913704172845012985953398870629752356350208851523981001370652440594827614129) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3588314304672838895183831105185314626811218527968650419026180418841118474367083869936193663959995041626271209248898624937803373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (32716355325635398474452584660237754760885318865317913704172845012985953398870629752356350208851523981001370652440594827614129 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanH0) - ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanP6) / (13 : Rat))) = N3.frac (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3588314304672838895183831105185314626811218527968650419026180418841118474367083869936193663959995041626271209248898624937803373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (32716355325635398474452584660237754760885318865317913704172845012985953398870629752356350208851523981001370652440594827614129 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3524629722096851832817125849140616433730114940002214541520690676515217597907972391236016073847067863898671895594737958851805899544972623473462867534129 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanH0) + ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanP6) / (13 : Rat))) = N3.frac (3524629722096851832817125849140616433730114940002214541520690676515217597907972391236016073847067863898671895594737958851805899544972623473462867534129) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15139754437 : Int) * 274877906944 - (3784938609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G020082E2AtanUp - q11EdgeS001G020082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3524629722096851832817125849140616433730114940002214541520690676515217597907972391236016073847067863898671895594737958851805899544972623473462867534129 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanH0) + ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G020082E2AtanUp - q11EdgeS001G020082E2AtanDown)) = N3.frac (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082E2AtanSeries.lo = N3.frac (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1e65f7c98ef0510
  have hBridge52 : q11EdgeS001G020082E2AtanSeries.hi = N3.frac (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5aceede5b5d03e9
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanH0) - ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanP6) / (13 : Rat))) = q11EdgeS001G020082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanH0) + ((q11EdgeS001G020082E2AtanDown * q11EdgeS001G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G020082E2AtanUp - q11EdgeS001G020082E2AtanDown)) = q11EdgeS001G020082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d218dd2af8ec6fd1 : q11EdgeS001G020082E2AtanShifted.lo = N3.frac (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0079eb0a71918ca : q11EdgeS001G020082E2AtanShifted.hi = N3.frac (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanShifted_exact : atanS q11EdgeS001G020082E2AtanReduced = q11EdgeS001G020082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082E2AtanReduced q11EdgeS001G020082E2AtanRatio q11EdgeS001G020082E2AtanIndex q11EdgeS001G020082E2AtanSeries q11EdgeS001G020082E2AtanShifted
    q11EdgeS001G020082E2AtanIndex_exact q11EdgeS001G020082E2AtanRatio_exact q11EdgeS001G020082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G020082E2AtanSeries.lo = N3.frac (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1e65f7c98ef0510
  have hBridge9 : q11EdgeS001G020082E2AtanSeries.hi = N3.frac (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5aceede5b5d03e9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3524629722096851832817100657547015694473289611512026158449524794819691303114420178145356074662950733513762581205077143178340528489570244215445604654799 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G020082E2AtanSeries.lo) = N3.frac (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3524629722329672812983494648321375835872800552446372942176052397584584538509514768004499696646913381263304640915161409772725081660642427067140714144049 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G020082E2AtanSeries.hi) = N3.frac (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G020082E2AtanShifted.lo = N3.frac (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d218dd2af8ec6fd1
  have hBridge21 : q11EdgeS001G020082E2AtanShifted.hi = N3.frac (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0079eb0a71918ca
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G020082E2AtanSeries.lo) = q11EdgeS001G020082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G020082E2AtanSeries.hi) = q11EdgeS001G020082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G020082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cb5e862101c46282 : q11EdgeS001G020082E2AtanPositive.lo = N3.frac (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5935c07f03bd7ce9 : q11EdgeS001G020082E2AtanPositive.hi = N3.frac (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082E2AtanPositive_exact : atanP q11EdgeS001G020082E2AtanMagnitude = q11EdgeS001G020082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082E2AtanMagnitude q11EdgeS001G020082E2AtanReduced q11EdgeS001G020082E2AtanShifted q11EdgeS001G020082E2AtanPositive
    q11EdgeS001G020082E2AtanReduced_exact q11EdgeS001G020082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E2AtanMagnitude = N3.frac (2008817343553097223241) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (2008817343553097223241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477122246703097223240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082E2AtanShifted.lo = N3.frac (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d218dd2af8ec6fd1
  have hBridge24 : q11EdgeS001G020082E2AtanShifted.hi = N3.frac (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0079eb0a71918ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (6316811042392732582547705400721099139510877212270692697246019544746619729453294827926916049539178208213330884433638134372237252332799504287114435172811803345913204833 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082E2AtanShifted.hi) = N3.frac (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (6316811042370529043588357414448228495823031849421095866531992924570417304676720156143427818969540787811828892914860981960417277089193091856543785451582260875243728799 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082E2AtanShifted.lo) = N3.frac (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082E2AtanPositive.lo = N3.frac (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb5e862101c46282
  have hBridge46 : q11EdgeS001G020082E2AtanPositive.hi = N3.frac (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5935c07f03bd7ce9
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082E2AtanShifted.hi) = q11EdgeS001G020082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082E2AtanShifted.lo) = q11EdgeS001G020082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082E2AtanValue_exact : atanI q11EdgeS001G020082E2AtanArgument = q11EdgeS001G020082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082E2AtanArgument q11EdgeS001G020082E2AtanMagnitude q11EdgeS001G020082E2AtanPositive q11EdgeS001G020082E2AtanValue
    q11EdgeS001G020082E2AtanMagnitude_exact q11EdgeS001G020082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E2AtanArgument = N3.frac (2008817343553097223241) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (2008817343553097223241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008817343553097223241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082E2AtanPositive.lo = N3.frac (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb5e862101c46282
  have hBridge10 : q11EdgeS001G020082E2AtanPositive.hi = N3.frac (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5935c07f03bd7ce9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1442613139799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18157607217859960553638492259630941598941634103498301219153062463866366271608877157254144386182575001293589776975077683399270454291702591403061463657516167019733450752 rfl
  have hInt13 : (32031116982370296784139182850095760094082786715198174336288199863740026608494122889265995303340106530431091583774723025075308910967430097121101875663753267573754343327 : Int) * 1099511627776 < ((1442613139799 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6255441992033072443337904826485929276482949809061355984050188446953923654630071168842936935431139554417244270310297547212787543012731577281285928342483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS001G020082E2AtanPositive.lo) = N3.frac (1442613139799) 1099511627776 := root129_rdn_cert (1442613139799 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1442613139801 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18157607405759622413899196889757815488491139130717217385411681268228736883300868205153312130132708340349872358185146636003646494241680449225314102886837324190995972095 rfl
  have hInt17 : (32031116982392500323220596082418095902755514063478355521379349403479027319286713815603584983540938692463078981901568750265683056447463385704732815371504980887845556321 : Int) * 1099511627776 ≤ (1442613139801 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6255441804133410583077200196359055386933444781842439817791569642591553042938080120943769191481006215360961689100228594608411503062753719459033289113162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS001G020082E2AtanPositive.hi) = N3.frac (1442613139801) 1099511627776 := root129_rup_cert (1442613139801 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082E2AtanValue.lo = N3.frac (1442613139799) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082E2AtanValue.hi = N3.frac (1442613139801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1442613139799 : Int) * 1099511627776 = (1442613139799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082E2AtanPositive.lo) = q11EdgeS001G020082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1442613139801 : Int) * 1099511627776 = (1442613139801 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082E2AtanPositive.hi) = q11EdgeS001G020082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082E2 : EV := ⟨⟨((-84462370333 : Rat) / 137438953472), ((-675698962393 : Rat) / 1099511627776)⟩, ⟨((-1935559009541 : Rat) / 2199023255552), ((-967779504097 : Rat) / 1099511627776)⟩, ⟨((1442613139799 : Rat) / 1099511627776), ((1442613139801 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082E2AtU_exact : edge q11EdgeS001G020082E2U q11EdgeS001G020082Y = q11EdgeS001G020082E2 := by
  refine q11Edge082_exact q11EdgeS001G020082E2U q11EdgeS001G020082Y q11EdgeS001G020082E2LogArgument q11EdgeS001G020082E2AtanArgument q11EdgeS001G020082E2LogValue q11EdgeS001G020082E2AtanValue q11EdgeS001G020082E2
    q11EdgeS001G020082E2LogArgument_exact q11EdgeS001G020082E2AtanArgument_exact q11EdgeS001G020082E2LogValue_exact q11EdgeS001G020082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082E2U = N3.frac (2008817343553097223241) (5010781627963400045000) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (5010781627963400045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010781627963400044999 rfl
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (2008817343553097223241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008817343553097223241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082E2LogValue.lo = N3.frac (-1935559009541) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082E2LogValue.hi = N3.frac (-967779504097) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1935559009541 : Int) * (2199023255552 : Int) = (-1935559009541 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.lo) = N3.frac (-1935559009541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-967779504097 : Int) * (1099511627776 : Int) = (-967779504097 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.hi) = N3.frac (-967779504097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082E2AtanValue.lo = N3.frac (1442613139799) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082E2AtanValue.hi = N3.frac (1442613139801) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1935559009541 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4134582265093 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4134582265093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2008817343553097223241 : Int) * (-4134582265093 : Int) * (11018825328384226446458843299840000 : Int) = (-8305620562465867877983422462626413 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8305620562465867877983422462626413) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1442613139799 : Int) * (8608457287800176911295971328 : Int) = (1198484895441424835208046875 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.lo) = N3.frac (1198484895441424835208046875) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8305620562465867877983422462626413 : Int) * 8608457287800176911295971328 + (1198484895441424835208046875 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (-6771559896300844088917122462626413 : Int) * 11018825328384226446458843299840000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.lo)) = N3.frac (-6771559896300844088917122462626413) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-967779504097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2067291131873 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2067291131873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2008817343553097223241 : Int) * (-2067291131873 : Int) * (5509412664192113223229421649920000 : Int) = (-4152810279879995458108700251460393 : Int) * 5010781627963400045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4152810279879995458108700251460393) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1442613139801 : Int) * (8608457287800176911295971328 : Int) = (1198484895443086382385703125 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.hi) = N3.frac (1198484895443086382385703125) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4152810279879995458108700251460393 : Int) * 8608457287800176911295971328 + (1198484895443086382385703125 : Int) * 5509412664192113223229421649920000) * (5509412664192113223229421649920000 : Int) = (-3385779946796420173381850251460393 : Int) * 5509412664192113223229421649920000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.hi)) = N3.frac (-3385779946796420173381850251460393) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-675698962664 : Int) * 11018825328384226446458843299840000 ≤ (-6771559896300844088917122462626413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608119884262353830913635371712512 rfl
  have hInt80 : (-6771559896300844088917122462626413 : Int) * 1099511627776 < ((-675698962664 : Int)+1) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10410705444121872615545207928127487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.lo))) = N3.frac (-675698962664) 1099511627776 := root129_rdn_cert (-675698962664 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5509412664192113223229421649920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-675698962393 : Int)-1) * 5509412664192113223229421649920000 < (-3385779946796420173381850251460393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1503441889564789865771884485804031 rfl
  have hInt84 : (-3385779946796420173381850251460393 : Int) * 1099511627776 ≤ (-675698962393 : Int) * 5509412664192113223229421649920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4005970774627323357457537164115968 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.hi))) = N3.frac (-675698962393) 1099511627776 := root129_rup_cert (-675698962393 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082E2.g.lo = N3.frac (-84462370333) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-675698962664 : Int) * 137438953472 = (-84462370333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.lo))) = q11EdgeS001G020082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082E2.g.hi = N3.frac (-675698962393) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-675698962393 : Int) * 1099511627776 = (-675698962393 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082E2AtanValue.hi))) = q11EdgeS001G020082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082E2.l.lo = N3.frac (-1935559009541) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1935559009541 : Int) * 2199023255552 = (-1935559009541 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.lo) = q11EdgeS001G020082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082E2.l.hi = N3.frac (-967779504097) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-967779504097 : Int) * 1099511627776 = (-967779504097 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082E2LogValue.hi) = q11EdgeS001G020082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082E2.a.lo = N3.frac (1442613139799) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1442613139799 : Int) * 1099511627776 = (1442613139799 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082E2AtanValue.lo = q11EdgeS001G020082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082E2.a.hi = N3.frac (1442613139801) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1442613139801 : Int) * 1099511627776 = (1442613139801 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082E2AtanValue.hi = q11EdgeS001G020082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082E2_exact : edge (q11EdgeS001G020082X - 2) q11EdgeS001G020082Y = q11EdgeS001G020082E2 := by
  rw [q11EdgeS001G020082E2U_exact]
  exact q11EdgeS001G020082E2AtU_exact

end Li2Lean.P0.Q11Data
end
