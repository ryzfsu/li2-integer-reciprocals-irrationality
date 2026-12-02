/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G019.Coordinates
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
def q11EdgeS004G019082E2U : Rat := ((18453799792478747849 : Rat) / 229218770443457005000)
def q11EdgeS004G019082E2LogArgument : Rat := ((30985773543287464661276822494318922126801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082E2AtanArgument : Rat := ((18453799792478747849 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082E2U_exact : q11EdgeS004G019082X - 2 = q11EdgeS004G019082E2U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 1 - (2 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (18453799792478747849 : Int) * 229218770443457005000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082X - (2 : Rat)) = N3.frac (18453799792478747849) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082E2U = N3.frac (18453799792478747849) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18453799792478747849 : Int) * 229218770443457005000 = (18453799792478747849 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X - (2 : Rat)) = q11EdgeS004G019082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082E2LogArgument_exact : q11EdgeS004G019082E2U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082E2LogArgument := by
  have hBridge1 : q11EdgeS004G019082E2U = N3.frac (18453799792478747849) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18453799792478747849 : Int) * (18453799792478747849 : Int) * (52541244723610238664621815283570025000000 : Int) = (340542726780888677176822494318922126801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082E2U * q11EdgeS004G019082E2U) = N3.frac (340542726780888677176822494318922126801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2U ^ 2) = (q11EdgeS004G019082E2U * q11EdgeS004G019082E2U) := pow_two q11EdgeS004G019082E2U
  have hBridge8 : (q11EdgeS004G019082E2U ^ 2) = N3.frac (340542726780888677176822494318922126801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((340542726780888677176822494318922126801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (30985773543287464661276822494318922126801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082E2U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (30985773543287464661276822494318922126801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082E2LogArgument = N3.frac (30985773543287464661276822494318922126801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30985773543287464661276822494318922126801 : Int) * 52541244723610238664621815283570025000000 = (30985773543287464661276822494318922126801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082E2U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082E2AtanArgument_exact : q11EdgeS004G019082E2U / q11EdgeS004G019082Y = q11EdgeS004G019082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G019082E2U = N3.frac (18453799792478747849) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18453799792478747849 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (18453799792478747849 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082E2U / q11EdgeS004G019082Y) = N3.frac (18453799792478747849) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082E2AtanArgument = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18453799792478747849 : Int) * 175057792790000000000 = (18453799792478747849 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082E2U / q11EdgeS004G019082Y) = q11EdgeS004G019082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082E2LogK : Int := -1
def q11EdgeS004G019082E2LogDown : Rat := ((1296856155033 : Rat) / 1099511627776)
def q11EdgeS004G019082E2LogUp : Rat := ((648428077517 : Rat) / 549755813888)
def q11EdgeS004G019082E2LogY : Rat := ((197344527257 : Rat) / 2396367782809)
theorem q11EdgeS004G019082E2LogK_exact : logRed q11EdgeS004G019082E2LogArgument = q11EdgeS004G019082E2LogK := by
  have hBridge1 : q11EdgeS004G019082E2LogArgument = N3.frac (30985773543287464661276822494318922126801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (23545369954014427517487054272750549113201 : Int) * 30985773543287464661276822494318922126801 + (-13885691236016175926348398174628102415097 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082E2LogArgument.num = (30985773543287464661276822494318922126801 : Int) ∧ q11EdgeS004G019082E2LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (23545369954014427517487054272750549113201) (-13885691236016175926348398174628102415097) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 30985773543287464661276822494318922126801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30985773543287464661276822494318922126801 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30985773543287464661276822494318922126801 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26270622361805119332310907641785012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30985773543287464661276822494318922126801 : Int) * 2 * (26270622361805119332310907641785012500000 : Int) = (30985773543287464661276822494318922126801 : Int) * 52541244723610238664621815283570025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G019082E2LogArgument / pow2z (-1 : Int)) = N3.frac (30985773543287464661276822494318922126801) (26270622361805119332310907641785012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (26270622361805119332310907641785012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26270622361805119332310907641785012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (30985773543287464661276822494318922126801 : Int) * 3 ≤ (4 : Int) * 26270622361805119332310907641785012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12125168817358083345413163084183283619597 rfl
  have hBridge43 : (q11EdgeS004G019082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (26270622361805119332310907641785012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26270622361805119332310907641785012499999 rfl
  have hInt46 : (2 : Int) * 26270622361805119332310907641785012500000 ≤ (30985773543287464661276822494318922126801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40416075906252155319208652199386741380403 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (134 : Int) - 135 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G019082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30985773543287464661276822494318922126801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G019082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G019082E2LogDown_exact : rdn (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK) = q11EdgeS004G019082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G019082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G019082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G019082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G019082E2LogArgument = N3.frac (30985773543287464661276822494318922126801) (52541244723610238664621815283570025000000) := rfl
  have hInt11 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26270622361805119332310907641785012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30985773543287464661276822494318922126801 : Int) * 2 * (26270622361805119332310907641785012500000 : Int) = (30985773543287464661276822494318922126801 : Int) * 52541244723610238664621815283570025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK) = N3.frac (30985773543287464661276822494318922126801) (26270622361805119332310907641785012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (26270622361805119332310907641785012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1296856155033 : Int) * 26270622361805119332310907641785012500000 ≤ (30985773543287464661276822494318922126801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23979013460095688417921980560908473124576 rfl
  have hInt19 : (30985773543287464661276822494318922126801 : Int) * 1099511627776 < ((1296856155033 : Int)+1) * 26270622361805119332310907641785012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291608901709430914388927080876539375423 rfl
  have hBridge20 : (rdn (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK)) = N3.frac (1296856155033) 1099511627776 := root129_rdn_cert (1296856155033 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G019082E2LogDown = N3.frac (1296856155033) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1296856155033 : Int) * 1099511627776 = (1296856155033 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK)) = q11EdgeS004G019082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G019082E2LogUp_exact : rup (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK) = q11EdgeS004G019082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G019082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G019082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G019082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G019082E2LogArgument = N3.frac (30985773543287464661276822494318922126801) (52541244723610238664621815283570025000000) := rfl
  have hInt18 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26270622361805119332310907641785012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30985773543287464661276822494318922126801 : Int) * 2 * (26270622361805119332310907641785012500000 : Int) = (30985773543287464661276822494318922126801 : Int) * 52541244723610238664621815283570025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK) = N3.frac (30985773543287464661276822494318922126801) (26270622361805119332310907641785012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (26270622361805119332310907641785012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1296856155034 : Int)-1) * 26270622361805119332310907641785012500000 < (30985773543287464661276822494318922126801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23979013460095688417921980560908473124575 rfl
  have hInt26 : (30985773543287464661276822494318922126801 : Int) * 1099511627776 ≤ (1296856155034 : Int) * 26270622361805119332310907641785012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2291608901709430914388927080876539375424 rfl
  have hBridge27 : (rup (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK)) = N3.frac (1296856155034) 1099511627776 := root129_rup_cert (1296856155034 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G019082E2LogUp = N3.frac (648428077517) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1296856155034 : Int) * 549755813888 = (648428077517 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G019082E2LogArgument / pow2z q11EdgeS004G019082E2LogK)) = q11EdgeS004G019082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G019082E2LogY_exact : logCoordinate q11EdgeS004G019082E2LogDown = q11EdgeS004G019082E2LogY := by
  have hBridge1 : q11EdgeS004G019082E2LogDown = N3.frac (1296856155033) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1296856155033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (197344527257 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082E2LogDown - (1 : Rat)) = N3.frac (197344527257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1296856155033 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2396367782809 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082E2LogDown + (1 : Rat)) = N3.frac (2396367782809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197344527257 : Int) * 1099511627776 * (2396367782809 : Int) = (197344527257 : Int) * 1099511627776 * (2396367782809 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082E2LogDown - (1 : Rat)) / (q11EdgeS004G019082E2LogDown + (1 : Rat))) = N3.frac (197344527257) (2396367782809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082E2LogDown = ((q11EdgeS004G019082E2LogDown - (1 : Rat)) / (q11EdgeS004G019082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082E2LogDown = N3.frac (197344527257) (2396367782809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt23 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197344527257 : Int) * 2396367782809 = (197344527257 : Int) * 2396367782809 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082E2LogDown = q11EdgeS004G019082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082E2LogH0 : Rat := ((3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364 : Rat) / 3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495)
def q11EdgeS004G019082E2LogH1 : Rat := ((180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181 : Rat) / 538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895)
def q11EdgeS004G019082E2LogH2 : Rat := ((18839346303739580675617860935203431179512265223882924935033517348736861357984 : Rat) / 93740233782424144657601939474058520272222857161141094761210752959338269947295)
def q11EdgeS004G019082E2LogH3 : Rat := ((468865681060874336402164551844913553533672559183545 : Rat) / 3264743632440461954887817943873296598262116304244739)
def q11EdgeS004G019082E2LogH4 : Rat := ((63518867817278747898731732 : Rat) / 568515276498007336997117619)
def q11EdgeS004G019082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082E2LogP1 : Rat := ((38944862438288815944049 : Rat) / 5742578550484922595930481)
def q11EdgeS004G019082E2LogP2 : Rat := ((1516702310337239098265862234112460915098514401 : Rat) / 32977208408489514695836544887609056548102184891361)
def q11EdgeS004G019082E2LogP3 : Rat := ((59067762835918609880280518140695029840097407215935761512562236749649 : Rat) / 189374209661462918500205938331431354085298701335638575275173238301693474641)
def q11EdgeS004G019082E2LogP4 : Rat := ((2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801 : Rat) / 1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321)
def q11EdgeS004G019082E2LogP5 : Rat := ((89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249 : Rat) / 6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401)
def q11EdgeS004G019082E2LogP6 : Rat := ((3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201 : Rat) / 35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881)
theorem q11EdgeS004G019082E2LogH6_exact : hsum (q11EdgeS004G019082E2LogY ^ 2) 6 0 = q11EdgeS004G019082E2LogH6 := by
  have hBridge1 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt2 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge6 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge8 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082E2LogH5_exact : hsum (q11EdgeS004G019082E2LogY ^ 2) 5 1 = q11EdgeS004G019082E2LogH5 := by
  have hBridge1 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt2 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge6 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge8 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38944862438288815944049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5742578550484922595930481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH6)) = q11EdgeS004G019082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 5 0 q11EdgeS004G019082E2LogH6 q11EdgeS004G019082E2LogH5 q11EdgeS004G019082E2LogH6_exact hBridge32
theorem q11EdgeS004G019082E2LogH4_exact : hsum (q11EdgeS004G019082E2LogY ^ 2) 4 2 = q11EdgeS004G019082E2LogH4 := by
  have hBridge1 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt2 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge6 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge8 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E2LogH4 = N3.frac (63518867817278747898731732) (568515276498007336997117619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63168364055334148555235291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38944862438288815944049 : Int) * (1 : Int) * (63168364055334148555235291 : Int) = (38944862438288815944049 : Int) * 5742578550484922595930481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH5) = N3.frac (38944862438288815944049) (63168364055334148555235291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63168364055334148555235291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (568515276498007336997117619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63168364055334148555235291 + (38944862438288815944049 : Int) * 9) * (568515276498007336997117619 : Int) = (63518867817278747898731732 : Int) * 9 * 63168364055334148555235291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH5)) = N3.frac (63518867817278747898731732) (568515276498007336997117619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (568515276498007336997117619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (568515276498007336997117619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63518867817278747898731732 : Int) * 568515276498007336997117619 = (63518867817278747898731732 : Int) * 568515276498007336997117619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH5)) = q11EdgeS004G019082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 4 1 q11EdgeS004G019082E2LogH5 q11EdgeS004G019082E2LogH4 q11EdgeS004G019082E2LogH5_exact hBridge32
theorem q11EdgeS004G019082E2LogH3_exact : hsum (q11EdgeS004G019082E2LogY ^ 2) 3 3 = q11EdgeS004G019082E2LogH3 := by
  have hBridge1 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt2 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge6 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge8 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E2LogH3 = N3.frac (468865681060874336402164551844913553533672559183545) (3264743632440461954887817943873296598262116304244739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E2LogH4 = N3.frac (63518867817278747898731732) (568515276498007336997117619) := rfl
  have hInt19 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (568515276498007336997117619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3264743632440461954887817943873296598262116304244739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38944862438288815944049 : Int) * (63518867817278747898731732 : Int) * (3264743632440461954887817943873296598262116304244739 : Int) = (2473733569379771418190559863014039496227372862868 : Int) * 5742578550484922595930481 * 568515276498007336997117619 := rfl
  have hBridge23 : ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH4) = N3.frac (2473733569379771418190559863014039496227372862868) (3264743632440461954887817943873296598262116304244739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3264743632440461954887817943873296598262116304244739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3264743632440461954887817943873296598262116304244739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3264743632440461954887817943873296598262116304244739 + (2473733569379771418190559863014039496227372862868 : Int) * 7) * (3264743632440461954887817943873296598262116304244739 : Int) = (468865681060874336402164551844913553533672559183545 : Int) * 7 * 3264743632440461954887817943873296598262116304244739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH4)) = N3.frac (468865681060874336402164551844913553533672559183545) (3264743632440461954887817943873296598262116304244739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3264743632440461954887817943873296598262116304244739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3264743632440461954887817943873296598262116304244739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468865681060874336402164551844913553533672559183545 : Int) * 3264743632440461954887817943873296598262116304244739 = (468865681060874336402164551844913553533672559183545 : Int) * 3264743632440461954887817943873296598262116304244739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH4)) = q11EdgeS004G019082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 3 2 q11EdgeS004G019082E2LogH4 q11EdgeS004G019082E2LogH3 q11EdgeS004G019082E2LogH4_exact hBridge32
theorem q11EdgeS004G019082E2LogH2_exact : hsum (q11EdgeS004G019082E2LogY ^ 2) 2 4 = q11EdgeS004G019082E2LogH2 := by
  have hBridge1 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt2 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge6 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge8 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E2LogH2 = N3.frac (18839346303739580675617860935203431179512265223882924935033517348736861357984) (93740233782424144657601939474058520272222857161141094761210752959338269947295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E2LogH3 = N3.frac (468865681060874336402164551844913553533672559183545) (3264743632440461954887817943873296598262116304244739) := rfl
  have hInt19 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3264743632440461954887817943873296598262116304244739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18748046756484828931520387894811704054444571432228218952242150591867653989459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38944862438288815944049 : Int) * (468865681060874336402164551844913553533672559183545 : Int) * (18748046756484828931520387894811704054444571432228218952242150591867653989459 : Int) = (18259909450950348819494608078345425013538758330941196558273351373841473705 : Int) * 5742578550484922595930481 * 3264743632440461954887817943873296598262116304244739 := rfl
  have hBridge23 : ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH3) = N3.frac (18259909450950348819494608078345425013538758330941196558273351373841473705) (18748046756484828931520387894811704054444571432228218952242150591867653989459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18748046756484828931520387894811704054444571432228218952242150591867653989459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93740233782424144657601939474058520272222857161141094761210752959338269947295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18748046756484828931520387894811704054444571432228218952242150591867653989459 + (18259909450950348819494608078345425013538758330941196558273351373841473705 : Int) * 5) * (93740233782424144657601939474058520272222857161141094761210752959338269947295 : Int) = (18839346303739580675617860935203431179512265223882924935033517348736861357984 : Int) * 5 * 18748046756484828931520387894811704054444571432228218952242150591867653989459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH3)) = N3.frac (18839346303739580675617860935203431179512265223882924935033517348736861357984) (93740233782424144657601939474058520272222857161141094761210752959338269947295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93740233782424144657601939474058520272222857161141094761210752959338269947295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93740233782424144657601939474058520272222857161141094761210752959338269947295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18839346303739580675617860935203431179512265223882924935033517348736861357984 : Int) * 93740233782424144657601939474058520272222857161141094761210752959338269947295 = (18839346303739580675617860935203431179512265223882924935033517348736861357984 : Int) * 93740233782424144657601939474058520272222857161141094761210752959338269947295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH3)) = q11EdgeS004G019082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 2 3 q11EdgeS004G019082E2LogH3 q11EdgeS004G019082E2LogH2 q11EdgeS004G019082E2LogH3_exact hBridge32
theorem q11EdgeS004G019082E2LogH1_exact : hsum (q11EdgeS004G019082E2LogY ^ 2) 1 5 = q11EdgeS004G019082E2LogH1 := by
  have hBridge1 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt2 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge6 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge8 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E2LogH1 = N3.frac (180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181) (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E2LogH2 = N3.frac (18839346303739580675617860935203431179512265223882924935033517348736861357984) (93740233782424144657601939474058520272222857161141094761210752959338269947295) := rfl
  have hInt19 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93740233782424144657601939474058520272222857161141094761210752959338269947295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38944862438288815944049 : Int) * (18839346303739580675617860935203431179512265223882924935033517348736861357984 : Int) * (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) = (733695750226422837975721280469187628574072030071866620279970639372406645953097209175783377103437216 : Int) * 5742578550484922595930481 * 93740233782424144657601939474058520272222857161141094761210752959338269947295 := rfl
  have hBridge23 : ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH2) = N3.frac (733695750226422837975721280469187628574072030071866620279970639372406645953097209175783377103437216) (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 + (733695750226422837975721280469187628574072030071866620279970639372406645953097209175783377103437216 : Int) * 3) * (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) = (180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181 : Int) * 3 * 538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH2)) = N3.frac (180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181) (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181 : Int) * 538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 = (180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181 : Int) * 538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH2)) = q11EdgeS004G019082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 1 4 q11EdgeS004G019082E2LogH2 q11EdgeS004G019082E2LogH1 q11EdgeS004G019082E2LogH2_exact hBridge32
theorem q11EdgeS004G019082E2LogH0_exact : hsum (q11EdgeS004G019082E2LogY ^ 2) 0 6 = q11EdgeS004G019082E2LogH0 := by
  have hBridge1 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt2 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge6 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge8 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082E2LogH0 = N3.frac (3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364) (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082E2LogH1 = N3.frac (180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181) (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895) := rfl
  have hInt19 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38944862438288815944049 : Int) * (180170581029023428711890814663885940785890953173175401491466407692888380597585858373262729173554770181 : Int) * (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) = (7016718493601886053113441563392754768097698693212951211350858384262385406416761762946742019352945838704315795793032749602869 : Int) * 5742578550484922595930481 * 538310655836391017621745280150250259471950643429310604613559311160547921854898283492260837389353998895 := rfl
  have hBridge23 : ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH1) = N3.frac (7016718493601886053113441563392754768097698693212951211350858384262385406416761762946742019352945838704315795793032749602869) (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 + (7016718493601886053113441563392754768097698693212951211350858384262385406416761762946742019352945838704315795793032749602869 : Int) * 1) * (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) = (3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364 : Int) * 1 * 3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH1)) = N3.frac (3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364) (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364 : Int) * 3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 = (3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364 : Int) * 3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082E2LogY ^ 2) * q11EdgeS004G019082E2LogH1)) = q11EdgeS004G019082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 0 5 q11EdgeS004G019082E2LogH1 q11EdgeS004G019082E2LogH0 q11EdgeS004G019082E2LogH1_exact hBridge32
theorem q11EdgeS004G019082E2LogP0_exact : (q11EdgeS004G019082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082E2LogP0 := by
  have hBridge1 : q11EdgeS004G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082E2LogP1_exact : (q11EdgeS004G019082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082E2LogP1 := by
  have hBridge1 : q11EdgeS004G019082E2LogP1 = N3.frac (38944862438288815944049) (5742578550484922595930481) := rfl
  have hBridge2 : q11EdgeS004G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt4 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge8 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge10 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38944862438288815944049 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 1 * 5742578550484922595930481 := rfl
  have hBridge15 : (q11EdgeS004G019082E2LogP0 * (q11EdgeS004G019082E2LogY ^ 2)) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38944862438288815944049 : Int) * 5742578550484922595930481 = (38944862438288815944049 : Int) * 5742578550484922595930481 := rfl
  have hBridge19 : (q11EdgeS004G019082E2LogP0 * (q11EdgeS004G019082E2LogY ^ 2)) = q11EdgeS004G019082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 0 q11EdgeS004G019082E2LogP0 q11EdgeS004G019082E2LogP1 q11EdgeS004G019082E2LogP0_exact hBridge19
theorem q11EdgeS004G019082E2LogP2_exact : (q11EdgeS004G019082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082E2LogP2 := by
  have hBridge1 : q11EdgeS004G019082E2LogP2 = N3.frac (1516702310337239098265862234112460915098514401) (32977208408489514695836544887609056548102184891361) := rfl
  have hBridge2 : q11EdgeS004G019082E2LogP1 = N3.frac (38944862438288815944049) (5742578550484922595930481) := rfl
  have hBridge3 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt4 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge8 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge10 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge9.trans hBridge8
  have hInt11 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32977208408489514695836544887609056548102184891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38944862438288815944049 : Int) * (38944862438288815944049 : Int) * (32977208408489514695836544887609056548102184891361 : Int) = (1516702310337239098265862234112460915098514401 : Int) * 5742578550484922595930481 * 5742578550484922595930481 := rfl
  have hBridge15 : (q11EdgeS004G019082E2LogP1 * (q11EdgeS004G019082E2LogY ^ 2)) = N3.frac (1516702310337239098265862234112460915098514401) (32977208408489514695836544887609056548102184891361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32977208408489514695836544887609056548102184891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32977208408489514695836544887609056548102184891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1516702310337239098265862234112460915098514401 : Int) * 32977208408489514695836544887609056548102184891361 = (1516702310337239098265862234112460915098514401 : Int) * 32977208408489514695836544887609056548102184891361 := rfl
  have hBridge19 : (q11EdgeS004G019082E2LogP1 * (q11EdgeS004G019082E2LogY ^ 2)) = q11EdgeS004G019082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 1 q11EdgeS004G019082E2LogP1 q11EdgeS004G019082E2LogP2 q11EdgeS004G019082E2LogP1_exact hBridge19
theorem q11EdgeS004G019082E2LogP3_exact : (q11EdgeS004G019082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082E2LogP3 := by
  have hBridge1 : q11EdgeS004G019082E2LogP3 = N3.frac (59067762835918609880280518140695029840097407215935761512562236749649) (189374209661462918500205938331431354085298701335638575275173238301693474641) := rfl
  have hBridge2 : q11EdgeS004G019082E2LogP2 = N3.frac (1516702310337239098265862234112460915098514401) (32977208408489514695836544887609056548102184891361) := rfl
  have hBridge3 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt4 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge8 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge10 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge9.trans hBridge8
  have hInt11 : (32977208408489514695836544887609056548102184891361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189374209661462918500205938331431354085298701335638575275173238301693474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1516702310337239098265862234112460915098514401 : Int) * (38944862438288815944049 : Int) * (189374209661462918500205938331431354085298701335638575275173238301693474641 : Int) = (59067762835918609880280518140695029840097407215935761512562236749649 : Int) * 32977208408489514695836544887609056548102184891361 * 5742578550484922595930481 := rfl
  have hBridge15 : (q11EdgeS004G019082E2LogP2 * (q11EdgeS004G019082E2LogY ^ 2)) = N3.frac (59067762835918609880280518140695029840097407215935761512562236749649) (189374209661462918500205938331431354085298701335638575275173238301693474641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189374209661462918500205938331431354085298701335638575275173238301693474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189374209661462918500205938331431354085298701335638575275173238301693474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59067762835918609880280518140695029840097407215935761512562236749649 : Int) * 189374209661462918500205938331431354085298701335638575275173238301693474641 = (59067762835918609880280518140695029840097407215935761512562236749649 : Int) * 189374209661462918500205938331431354085298701335638575275173238301693474641 := rfl
  have hBridge19 : (q11EdgeS004G019082E2LogP2 * (q11EdgeS004G019082E2LogY ^ 2)) = q11EdgeS004G019082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 2 q11EdgeS004G019082E2LogP2 q11EdgeS004G019082E2LogP3 q11EdgeS004G019082E2LogP2_exact hBridge19
theorem q11EdgeS004G019082E2LogP4_exact : (q11EdgeS004G019082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082E2LogP4 := by
  have hBridge1 : q11EdgeS004G019082E2LogP4 = N3.frac (2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801) (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321) := rfl
  have hBridge2 : q11EdgeS004G019082E2LogP3 = N3.frac (59067762835918609880280518140695029840097407215935761512562236749649) (189374209661462918500205938331431354085298701335638575275173238301693474641) := rfl
  have hBridge3 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt4 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge8 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge10 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge9.trans hBridge8
  have hInt11 : (189374209661462918500205938331431354085298701335638575275173238301693474641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59067762835918609880280518140695029840097407215935761512562236749649 : Int) * (38944862438288815944049 : Int) * (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 : Int) = (2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801 : Int) * 189374209661462918500205938331431354085298701335638575275173238301693474641 * 5742578550484922595930481 := rfl
  have hBridge15 : (q11EdgeS004G019082E2LogP3 * (q11EdgeS004G019082E2LogY ^ 2)) = N3.frac (2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801) (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801 : Int) * 1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 = (2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801 : Int) * 1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 := rfl
  have hBridge19 : (q11EdgeS004G019082E2LogP3 * (q11EdgeS004G019082E2LogY ^ 2)) = q11EdgeS004G019082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 3 q11EdgeS004G019082E2LogP3 q11EdgeS004G019082E2LogP4 q11EdgeS004G019082E2LogP3_exact hBridge19
theorem q11EdgeS004G019082E2LogP5_exact : (q11EdgeS004G019082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082E2LogP5 := by
  have hBridge1 : q11EdgeS004G019082E2LogP5 = N3.frac (89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249) (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401) := rfl
  have hBridge2 : q11EdgeS004G019082E2LogP4 = N3.frac (2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801) (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321) := rfl
  have hBridge3 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt4 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge8 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge10 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge9.trans hBridge8
  have hInt11 : (1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2300385898182318738838030698639432423548646365793356751730698790886858932363978917204388801 : Int) * (38944862438288815944049 : Int) * (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 : Int) = (89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249 : Int) * 1087496274416951550751000565960101534286768976624869908310220830627369539100804613115678459372432321 * 5742578550484922595930481 := rfl
  have hBridge15 : (q11EdgeS004G019082E2LogP4 * (q11EdgeS004G019082E2LogY ^ 2)) = N3.frac (89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249) (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249 : Int) * 6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 = (89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249 : Int) * 6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 := rfl
  have hBridge19 : (q11EdgeS004G019082E2LogP4 * (q11EdgeS004G019082E2LogY ^ 2)) = q11EdgeS004G019082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 4 q11EdgeS004G019082E2LogP4 q11EdgeS004G019082E2LogP5 q11EdgeS004G019082E2LogP4_exact hBridge19
theorem q11EdgeS004G019082E2LogP6_exact : (q11EdgeS004G019082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082E2LogP6 := by
  have hBridge1 : q11EdgeS004G019082E2LogP6 = N3.frac (3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201) (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881) := rfl
  have hBridge2 : q11EdgeS004G019082E2LogP5 = N3.frac (89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249) (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401) := rfl
  have hBridge3 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hInt4 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge8 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge10 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge9.trans hBridge8
  have hInt11 : (6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89588212359689865652777286701011058415030575212195649749223244143805399028731156077356104195067075197446858195249 : Int) * (38944862438288815944049 : Int) * (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 : Int) = (3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201 : Int) * 6245032779199051248186927120015548115803471934056372054037854229338005285528948962646845365181257918822286111116513193476401 * 5742578550484922595930481 := rfl
  have hBridge15 : (q11EdgeS004G019082E2LogP5 * (q11EdgeS004G019082E2LogY ^ 2)) = N3.frac (3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201) (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201 : Int) * 35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 = (3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201 : Int) * 35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 := rfl
  have hBridge19 : (q11EdgeS004G019082E2LogP5 * (q11EdgeS004G019082E2LogY ^ 2)) = q11EdgeS004G019082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2LogY ^ 2) 5 q11EdgeS004G019082E2LogP5 q11EdgeS004G019082E2LogP6 q11EdgeS004G019082E2LogP5_exact hBridge19
def q11EdgeS004G019082E2LogPositive : QI := ⟨((-580619428269 : Rat) / 1099511627776), ((-580619428267 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082E2LogPositive_exact : logPos q11EdgeS004G019082E2LogArgument q11EdgeS004G019082E2LogK = q11EdgeS004G019082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082E2LogArgument q11EdgeS004G019082E2LogK q11EdgeS004G019082E2LogDown q11EdgeS004G019082E2LogUp q11EdgeS004G019082E2LogY q11EdgeS004G019082E2LogH0 q11EdgeS004G019082E2LogP6 q11EdgeS004G019082E2LogPositive
    q11EdgeS004G019082E2LogDown_exact q11EdgeS004G019082E2LogUp_exact q11EdgeS004G019082E2LogY_exact q11EdgeS004G019082E2LogH0_exact q11EdgeS004G019082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E2LogDown = N3.frac (1296856155033) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082E2LogUp = N3.frac (648428077517) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082E2LogY = N3.frac (197344527257) (2396367782809) := rfl
  have hBridge7 : q11EdgeS004G019082E2LogH0 = N3.frac (3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364) (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495) := rfl
  have hBridge8 : q11EdgeS004G019082E2LogP6 = N3.frac (3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201) (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1296856155033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1296856155032 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2396367782809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2396367782808 rfl
  have hInt15 : (0 : Int) * 2396367782809 ≤ (197344527257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197344527257 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G019082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197344527257 : Int) * (3098307944197132253905642365971089072090816306051117117960088701906575001743246498273135197784075615655735940798467063520421364 : Int) * (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 : Int) = (611434116544190601062115884597475556661200936488884736120574009071539838299034931094132532469945596334322437297297621760722544244023118548 : Int) * 2396367782809 * 3091291225703530367852528924407696317322718607357904166748737843522312616336829736510188455764722669817031625002674030770818495 := rfl
  have hBridge21 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0) = N3.frac (611434116544190601062115884597475556661200936488884736120574009071539838299034931094132532469945596334322437297297621760722544244023118548) (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (611434116544190601062115884597475556661200936488884736120574009071539838299034931094132532469945596334322437297297621760722544244023118548 : Int) * (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 : Int) = (1222868233088381202124231769194951113322401872977769472241148018143079676598069862188265064939891192668644874594595243521445088488046237096 : Int) * 1 * 7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) = N3.frac (1222868233088381202124231769194951113322401872977769472241148018143079676598069862188265064939891192668644874594595243521445088488046237096) (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85939958363190082870556188647680433184682455216211829040451952883131401360143893286054148017694271423542166218593499677668183165302518757768387720471512465756729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197344527257 : Int) * (3489000606440327698318438621723127357187445304841897980656638225613003216377481250153167301133582728652620687801293137581231872301623201 : Int) * (85939958363190082870556188647680433184682455216211829040451952883131401360143893286054148017694271423542166218593499677668183165302518757768387720471512465756729 : Int) = (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657 : Int) * 2396367782809 * 35862591284903715385149124368045268424883970110261103994950437766825433478800675013291595793930336869406519041259429590048337841888667756959710078881 := rfl
  have hBridge31 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) = N3.frac (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657) (85939958363190082870556188647680433184682455216211829040451952883131401360143893286054148017694271423542166218593499677668183165302518757768387720471512465756729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2396367782809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (197344527257 : Int) * (197344527257 : Int) * (5742578550484922595930481 : Int) = (38944862438288815944049 : Int) * 2396367782809 * 2396367782809 := rfl
  have hBridge36 : (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) = N3.frac (38944862438288815944049) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G019082E2LogY ^ 2) = (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogY) := pow_two q11EdgeS004G019082E2LogY
  have hBridge38 : (q11EdgeS004G019082E2LogY ^ 2) = N3.frac (38944862438288815944049) (5742578550484922595930481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5742578550484922595930481 - (38944862438288815944049 : Int) * 1) * (5742578550484922595930481 : Int) = (5703633688046633779986432 : Int) * 1 * 5742578550484922595930481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2)) = N3.frac (5703633688046633779986432) (5742578550484922595930481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (85939958363190082870556188647680433184682455216211829040451952883131401360143893286054148017694271423542166218593499677668183165302518757768387720471512465756729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5742578550484922595930481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (85357133099768291084924720752851738402623964088450955338279348569687395078962800981149071968608008045091607877084778514099526880373866649413531388428451670130688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5703633688046633779986432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657 : Int) * 5742578550484922595930481 * (85357133099768291084924720752851738402623964088450955338279348569687395078962800981149071968608008045091607877084778514099526880373866649413531388428451670130688 : Int) = (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657 : Int) * 85939958363190082870556188647680433184682455216211829040451952883131401360143893286054148017694271423542166218593499677668183165302518757768387720471512465756729 * (5703633688046633779986432 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))) = N3.frac (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657) (85357133099768291084924720752851738402623964088450955338279348569687395078962800981149071968608008045091607877084778514099526880373866649413531388428451670130688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85357133099768291084924720752851738402623964088450955338279348569687395078962800981149071968608008045091607877084778514099526880373866649413531388428451670130688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657 : Int) * (42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 : Int) = (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657 : Int) * 1 * 85357133099768291084924720752851738402623964088450955338279348569687395078962800981149071968608008045091607877084778514099526880373866649413531388428451670130688 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2)))) = N3.frac (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657) (42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G019082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G019082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G019082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G019082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((648428077517 : Int) * 1099511627776 - (1296856155033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G019082E2LogUp - q11EdgeS004G019082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1296856155033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1296856155033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1296856155033 : Int) = (1 : Int) * 1099511627776 * (1296856155033 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G019082E2LogUp - q11EdgeS004G019082E2LogDown) / q11EdgeS004G019082E2LogDown) = N3.frac (1) (1296856155033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1222868233088381202124231769194951113322401872977769472241148018143079676598069862188265064939891192668644874594595243521445088488046237096 : Int) * 42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 - (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657 : Int) * 7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455) * (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 : Int) = (387488469460237368007356739666566935737231647803802245317222012277662986711665957939489216767683790095056619093258711273805306984572676470960093875726275240351169 : Int) * 7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 * 42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) = N3.frac (387488469460237368007356739666566935737231647803802245317222012277662986711665957939489216767683790095056619093258711273805306984572676470960093875726275240351169) (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G019082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((387488469460237368007356739666566935737231647803802245317222012277662986711665957939489216767683790095056619093258711273805306984572676470960093875726275240351169 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920) * (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 : Int) = (-118212754691251084317148670966375441528527697919183208876893885687524076972354868364883124149102508606357311616947797578802183640751776448293987059722674669450889795375846998031 : Int) * 2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) + ((q11EdgeS004G019082E2LogK : Rat) * L2.hi)) = N3.frac (-118212754691251084317148670966375441528527697919183208876893885687524076972354868364883124149102508606357311616947797578802183640751776448293987059722674669450889795375846998031) (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (782440386747876001611809940234474268690719670810800423934227361888801121557159008993866493045573407080006405539943803045912329736760444286290704393927473642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1222868233088381202124231769194951113322401872977769472241148018143079676598069862188265064939891192668644874594595243521445088488046237096 : Int) * 42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 + (688535175277352779204815183650321219047760174819568610119307201072473428768034517371858159883437443792651538208284380989246464275064823115088089657 : Int) * 7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455) * (782440386747876001611809940234474268690719670810800423934227361888801121557159008993866493045573407080006405539943803045912329736760444286290704393927473642864640 : Int) = (129162823153437702292212416157426488469144394379299166312150721608258703501261310005551233521531564830881265737358634314336072755493831194010117002089644976737813 : Int) * 7407870700556085058774564909266412787518037688038469041592775528280756267331256547209059986979656038828219060913492295814429358081320252455 * 42678566549884145542462360376425869201311982044225477669139674284843697539481400490574535984304004022545803938542389257049763440186933324706765694214225835065344 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) = N3.frac (129162823153437702292212416157426488469144394379299166312150721608258703501261310005551233521531564830881265737358634314336072755493831194010117002089644976737813) (782440386747876001611809940234474268690719670810800423934227361888801121557159008993866493045573407080006405539943803045912329736760444286290704393927473642864640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (782440386747876001611809940234474268690719670810800423934227361888801121557159008993866493045573407080006405539943803045912329736760444286290704393927473642864640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1296856155033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((129162823153437702292212416157426488469144394379299166312150721608258703501261310005551233521531564830881265737358634314336072755493831194010117002089644976737813 : Int) * 1296856155033 + (1 : Int) * 782440386747876001611809940234474268690719670810800423934227361888801121557159008993866493045573407080006405539943803045912329736760444286290704393927473642864640) * (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 : Int) = (387488469462123115759375594817025050850814001642352676543860274331538033896855430604704745830733648033990204095864481476187796935746328812059807719814702110255679 : Int) * 782440386747876001611809940234474268690719670810800423934227361888801121557159008993866493045573407080006405539943803045912329736760444286290704393927473642864640 * 1296856155033 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) + ((q11EdgeS004G019082E2LogUp - q11EdgeS004G019082E2LogDown) / q11EdgeS004G019082E2LogDown)) = N3.frac (387488469462123115759375594817025050850814001642352676543860274331538033896855430604704745830733648033990204095864481476187796935746328812059807719814702110255679) (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G019082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((387488469462123115759375594817025050850814001642352676543860274331538033896855430604704745830733648033990204095864481476187796935746328812059807719814702110255679 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920) * (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 : Int) = (-118212754691071245397092692543189926781058960921649996784235802623796941461243403411376470131871393745258527696493534804942920300012194028875895206266300672452733999975057506289 : Int) * 2347321160243628004835429820703422806072159012432401271802682085666403364671477026981599479136720221240019216619831409137736989210281332858872113181782420928593920 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) + ((q11EdgeS004G019082E2LogUp - q11EdgeS004G019082E2LogDown) / q11EdgeS004G019082E2LogDown)) + ((q11EdgeS004G019082E2LogK : Rat) * L2.lo)) = N3.frac (-118212754691071245397092692543189926781058960921649996784235802623796941461243403411376470131871393745258527696493534804942920300012194028875895206266300672452733999975057506289) (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-580619428269 : Int) * 223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 ≤ (-118212754691251084317148670966375441528527697919183208876893885687524076972354868364883124149102508606357311616947797578802183640751776448293987059722674669450889795375846998031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77051172459650131637620461655727360536024189084722637039009555975229403452451602594085596169727940605108209416898634567962925043481123592573606118803931842714909480212123090944 rfl
  have hInt114 : (-118212754691251084317148670966375441528527697919183208876893885687524076972354868364883124149102508606357311616947797578802183640751776448293987059722674669450889795375846998031 : Int) * 1099511627776 < ((-580619428269 : Int)+1) * 223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146806817828476623584264248723245914274019051694429400753452038193090619576062975937332200836566330982265449394654501221692473250040884622269391735598841149285090519787876909055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) + ((q11EdgeS004G019082E2LogK : Rat) * L2.hi))) = N3.frac (-580619428269) 1099511627776 := root129_rdn_cert (-580619428269 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-580619428267 : Int)-1) * 223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 < (-118212754691071245397092692543189926781058960921649996784235802623796941461243403411376470131871393745258527696493534804942920300012194028875895206266300672452733999975057506289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50928165899750145532774850490558677554557872925906847248987869130809946430014341795700452485381717330495914449385116091129528438857639875433233506482775121884977860974252916735 rfl
  have hInt118 : (-118212754691071245397092692543189926781058960921649996784235802623796941461243403411376470131871393745258527696493534804942920300012194028875895206266300672452733999975057506289 : Int) * 1099511627776 ≤ (-580619428267 : Int) * 223857990288126755221884710378973274810043240779152037792461594168320023028514578531417797006294271587373658811553135789655398293522008214842997854402772992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172929824388376609689109859888414597255485367853245190543473725037510076598500236735717344520912554256877744362168019698525869854664368339409764347919997870115022139025747083264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) + ((q11EdgeS004G019082E2LogUp - q11EdgeS004G019082E2LogDown) / q11EdgeS004G019082E2LogDown)) + ((q11EdgeS004G019082E2LogK : Rat) * L2.lo))) = N3.frac (-580619428267) 1099511627776 := root129_rup_cert (-580619428267 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G019082E2LogPositive.lo = N3.frac (-580619428269) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G019082E2LogPositive.hi = N3.frac (-580619428267) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-580619428269 : Int) * 1099511627776 = (-580619428269 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) + ((q11EdgeS004G019082E2LogK : Rat) * L2.hi))) = q11EdgeS004G019082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-580619428267 : Int) * 1099511627776 = (-580619428267 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082E2LogY * q11EdgeS004G019082E2LogP6) / ((1 : Rat) - (q11EdgeS004G019082E2LogY ^ 2))))) + ((q11EdgeS004G019082E2LogUp - q11EdgeS004G019082E2LogDown) / q11EdgeS004G019082E2LogDown)) + ((q11EdgeS004G019082E2LogK : Rat) * L2.lo))) = q11EdgeS004G019082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G019082E2LogValue : QI := ⟨((-580619428269 : Rat) / 1099511627776), ((-580619428267 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082E2LogValue_exact : logI q11EdgeS004G019082E2LogArgument = q11EdgeS004G019082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082E2LogArgument q11EdgeS004G019082E2LogK q11EdgeS004G019082E2LogPositive q11EdgeS004G019082E2LogValue q11EdgeS004G019082E2LogK_exact q11EdgeS004G019082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E2LogArgument = N3.frac (30985773543287464661276822494318922126801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (30985773543287464661276822494318922126801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30985773543287464661276822494318922126800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082E2LogPositive.lo = N3.frac (-580619428269) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G019082E2LogPositive.hi = N3.frac (-580619428267) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G019082E2LogValue.lo = N3.frac (-580619428269) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G019082E2LogValue.hi = N3.frac (-580619428267) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-580619428269 : Int) * 1099511627776 = (-580619428269 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G019082E2LogPositive.lo = q11EdgeS004G019082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-580619428267 : Int) * 1099511627776 = (-580619428267 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G019082E2LogPositive.hi = q11EdgeS004G019082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082E2AtanMagnitude : Rat := ((18453799792478747849 : Rat) / 175057792790000000000)
def q11EdgeS004G019082E2AtanReduced : Rat := ((18453799792478747849 : Rat) / 175057792790000000000)
def q11EdgeS004G019082E2AtanRatio : Rat := ((18453799792478747849 : Rat) / 175057792790000000000)
def q11EdgeS004G019082E2AtanDown : Rat := ((115905536823 : Rat) / 1099511627776)
def q11EdgeS004G019082E2AtanUp : Rat := ((14488192103 : Rat) / 137438953472)
def q11EdgeS004G019082E2AtanIndex : Nat := 0
theorem q11EdgeS004G019082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082E2AtanArgument = q11EdgeS004G019082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082E2AtanArgument = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (18453799792478747849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18453799792478747849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082E2AtanMagnitude = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18453799792478747849 : Int) * 175057792790000000000 = (18453799792478747849 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082E2AtanArgument = q11EdgeS004G019082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082E2AtanMagnitude = q11EdgeS004G019082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G019082E2AtanMagnitude = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (18453799792478747849 : Int) * 1 ≤ (1 : Int) * 175057792790000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156603992997521252151 rfl
  have hBridge6 : q11EdgeS004G019082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082E2AtanReduced = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18453799792478747849 : Int) * 175057792790000000000 = (18453799792478747849 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082E2AtanMagnitude = q11EdgeS004G019082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082E2AtanIndex_exact : atIdx q11EdgeS004G019082E2AtanReduced = q11EdgeS004G019082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G019082E2AtanReduced = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18453799792478747849 : Int) * 8 < (1 : Int) * 175057792790000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27427394450170017207 rfl
  have hBridge13 : q11EdgeS004G019082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G019082E2AtanIndex]
theorem q11EdgeS004G019082E2AtanRatio_exact : (q11EdgeS004G019082E2AtanReduced - (q11EdgeS004G019082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082E2AtanReduced * ((q11EdgeS004G019082E2AtanIndex : Rat) / 4)) = q11EdgeS004G019082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G019082E2AtanReduced = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G019082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G019082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G019082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18453799792478747849 : Int) * 1 - (0 : Int) * 175057792790000000000) * (175057792790000000000 : Int) = (18453799792478747849 : Int) * 175057792790000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G019082E2AtanReduced - ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (18453799792478747849) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18453799792478747849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 175057792790000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G019082E2AtanReduced * ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082E2AtanReduced * ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18453799792478747849 : Int) * 1 * (175057792790000000000 : Int) = (18453799792478747849 : Int) * 175057792790000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082E2AtanReduced - ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082E2AtanReduced * ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18453799792478747849) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082E2AtanRatio = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt35 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18453799792478747849 : Int) * 175057792790000000000 = (18453799792478747849 : Int) * 175057792790000000000 := rfl
  have hBridge38 : ((q11EdgeS004G019082E2AtanReduced - ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082E2AtanReduced * ((q11EdgeS004G019082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082E2AtanDown_exact : rdn q11EdgeS004G019082E2AtanRatio = q11EdgeS004G019082E2AtanDown := by
  have hBridge1 : q11EdgeS004G019082E2AtanRatio = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt2 : 0 < (175057792790000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115905536823 : Int) * 175057792790000000000 ≤ (18453799792478747849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106270143170248653824 rfl
  have hInt4 : (18453799792478747849 : Int) * 1099511627776 < ((115905536823 : Int)+1) * 175057792790000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68787649619751346175 rfl
  have hBridge5 : (rdn q11EdgeS004G019082E2AtanRatio) = N3.frac (115905536823) 1099511627776 := root129_rdn_cert (115905536823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115905536823 : Int) * 1099511627776 = (115905536823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082E2AtanRatio) = q11EdgeS004G019082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082E2AtanUp_exact : rup q11EdgeS004G019082E2AtanRatio = q11EdgeS004G019082E2AtanUp := by
  have hBridge1 : q11EdgeS004G019082E2AtanRatio = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt2 : 0 < (175057792790000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115905536824 : Int)-1) * 175057792790000000000 < (18453799792478747849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106270143170248653823 rfl
  have hInt4 : (18453799792478747849 : Int) * 1099511627776 ≤ (115905536824 : Int) * 175057792790000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68787649619751346176 rfl
  have hBridge5 : (rup q11EdgeS004G019082E2AtanRatio) = N3.frac (115905536824) 1099511627776 := root129_rup_cert (115905536824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082E2AtanUp = N3.frac (14488192103) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115905536824 : Int) * 137438953472 = (14488192103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082E2AtanRatio) = q11EdgeS004G019082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082E2AtanH0 : Rat := ((990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G019082E2AtanH1 : Rat := ((816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G019082E2AtanH2 : Rat := ((134976605188682565529405838719529273601449715250289035453899362744152534157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G019082E2AtanH3 : Rat := ((15938832075933880611269912647599365016726045175911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G019082E2AtanH4 : Rat := ((13177277174564870641367975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082E2AtanP1 : Rat := ((13434093466227808933329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082E2AtanP2 : Rat := ((180474867259344706161514993966732496767022241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082E2AtanP3 : Rat := ((2424516235067093831489142704227688120953920812694753583745829170289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082E2AtanP4 : Rat := ((32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082E2AtanP5 : Rat := ((437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082E2AtanP6 : Rat := ((5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082E2AtanH6_exact : hsum (-q11EdgeS004G019082E2AtanDown ^ 2) 6 0 = q11EdgeS004G019082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge8 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (-13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082E2AtanH5_exact : hsum (-q11EdgeS004G019082E2AtanDown ^ 2) 5 1 = q11EdgeS004G019082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge8 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (-13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13434093466227808933329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH6)) = q11EdgeS004G019082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E2AtanDown ^ 2) 5 0 q11EdgeS004G019082E2AtanH6 q11EdgeS004G019082E2AtanH5 q11EdgeS004G019082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_48e751cf5a817e6d : q11EdgeS004G019082E2AtanH4 = N3.frac (13177277174564870641367975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanH4_exact : hsum (-q11EdgeS004G019082E2AtanDown ^ 2) 4 2 = q11EdgeS004G019082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge8 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (-13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E2AtanH4 = N3.frac (13177277174564870641367975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48e751cf5a817e6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13434093466227808933329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13434093466227808933329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH5) = N3.frac (-13434093466227808933329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13434093466227808933329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13177277174564870641367975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH5)) = N3.frac (13177277174564870641367975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13177277174564870641367975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13177277174564870641367975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH5)) = q11EdgeS004G019082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E2AtanDown ^ 2) 4 1 q11EdgeS004G019082E2AtanH5 q11EdgeS004G019082E2AtanH4 q11EdgeS004G019082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8d2eece650c7ecd6 : q11EdgeS004G019082E2AtanH3 = N3.frac (15938832075933880611269912647599365016726045175911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanH3_exact : hsum (-q11EdgeS004G019082E2AtanDown ^ 2) 3 3 = q11EdgeS004G019082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge8 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (-13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E2AtanH3 = N3.frac (15938832075933880611269912647599365016726045175911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d2eece650c7ecd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E2AtanH4 = N3.frac (13177277174564870641367975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48e751cf5a817e6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13434093466227808933329 : Int) * (13177277174564870641367975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19669419243721641281517216039964028498458970975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH4) = N3.frac (-19669419243721641281517216039964028498458970975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19669419243721641281517216039964028498458970975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15938832075933880611269912647599365016726045175911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH4)) = N3.frac (15938832075933880611269912647599365016726045175911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15938832075933880611269912647599365016726045175911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15938832075933880611269912647599365016726045175911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH4)) = q11EdgeS004G019082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E2AtanDown ^ 2) 3 2 q11EdgeS004G019082E2AtanH4 q11EdgeS004G019082E2AtanH3 q11EdgeS004G019082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d641849572e97ee : q11EdgeS004G019082E2AtanH2 = N3.frac (134976605188682565529405838719529273601449715250289035453899362744152534157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanH2_exact : hsum (-q11EdgeS004G019082E2AtanDown ^ 2) 2 4 = q11EdgeS004G019082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge8 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (-13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E2AtanH2 = N3.frac (134976605188682565529405838719529273601449715250289035453899362744152534157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d641849572e97ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E2AtanH3 = N3.frac (15938832075933880611269912647599365016726045175911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d2eece650c7ecd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13434093466227808933329 : Int) * (15938832075933880611269912647599365016726045175911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-214123759850605569701613767535090423453308961826724864292862951075837719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH3) = N3.frac (-214123759850605569701613767535090423453308961826724864292862951075837719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-214123759850605569701613767535090423453308961826724864292862951075837719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134976605188682565529405838719529273601449715250289035453899362744152534157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH3)) = N3.frac (134976605188682565529405838719529273601449715250289035453899362744152534157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134976605188682565529405838719529273601449715250289035453899362744152534157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134976605188682565529405838719529273601449715250289035453899362744152534157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH3)) = q11EdgeS004G019082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E2AtanDown ^ 2) 2 3 q11EdgeS004G019082E2AtanH3 q11EdgeS004G019082E2AtanH2 q11EdgeS004G019082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb5ab1d7096b2453 : q11EdgeS004G019082E2AtanH1 = N3.frac (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanH1_exact : hsum (-q11EdgeS004G019082E2AtanDown ^ 2) 1 5 = q11EdgeS004G019082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge8 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (-13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E2AtanH1 = N3.frac (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb5ab1d7096b2453
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E2AtanH2 = N3.frac (134976605188682565529405838719529273601449715250289035453899362744152534157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d641849572e97ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13434093466227808933329 : Int) * (134976605188682565529405838719529273601449715250289035453899362744152534157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1813288329858891027179111150840311109386802478791604943701870902688480466006353749300378408218653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH2) = N3.frac (-1813288329858891027179111150840311109386802478791604943701870902688480466006353749300378408218653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1813288329858891027179111150840311109386802478791604943701870902688480466006353749300378408218653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH2)) = N3.frac (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH2)) = q11EdgeS004G019082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E2AtanDown ^ 2) 1 4 q11EdgeS004G019082E2AtanH2 q11EdgeS004G019082E2AtanH1 q11EdgeS004G019082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f7e14257e2dc72c : q11EdgeS004G019082E2AtanH0 = N3.frac (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanH0_exact : hsum (-q11EdgeS004G019082E2AtanDown ^ 2) 0 6 = q11EdgeS004G019082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge8 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (-13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082E2AtanH0 = N3.frac (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f7e14257e2dc72c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082E2AtanH1 = N3.frac (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb5ab1d7096b2453
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13434093466227808933329 : Int) * (816915143839973708640546023422756630793880833670936501598505406303489153027527550510939268245925801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3658171465441047172132746030524248276577439912695758905801431115335008421239873200418705629107156775993306807858629973843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH1) = N3.frac (-3658171465441047172132746030524248276577439912695758905801431115335008421239873200418705629107156775993306807858629973843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3658171465441047172132746030524248276577439912695758905801431115335008421239873200418705629107156775993306807858629973843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH1)) = N3.frac (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082E2AtanDown ^ 2)) * q11EdgeS004G019082E2AtanH1)) = q11EdgeS004G019082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082E2AtanDown ^ 2) 0 5 q11EdgeS004G019082E2AtanH1 q11EdgeS004G019082E2AtanH0 q11EdgeS004G019082E2AtanH1_exact hBridge33
theorem q11EdgeS004G019082E2AtanP0_exact : (q11EdgeS004G019082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a4ec5f62f217218 : q11EdgeS004G019082E2AtanP1 = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanP1_exact : (q11EdgeS004G019082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G019082E2AtanP1 = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a4ec5f62f217218
  have hBridge2 : q11EdgeS004G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge10 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13434093466227808933329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E2AtanP0 * (q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13434093466227808933329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13434093466227808933329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E2AtanP0 * (q11EdgeS004G019082E2AtanDown ^ 2)) = q11EdgeS004G019082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2AtanDown ^ 2) 0 q11EdgeS004G019082E2AtanP0 q11EdgeS004G019082E2AtanP1 q11EdgeS004G019082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2cb3666ac17f0849 : q11EdgeS004G019082E2AtanP2 = N3.frac (180474867259344706161514993966732496767022241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanP2_exact : (q11EdgeS004G019082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G019082E2AtanP2 = N3.frac (180474867259344706161514993966732496767022241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2cb3666ac17f0849
  have hBridge2 : q11EdgeS004G019082E2AtanP1 = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a4ec5f62f217218
  have hBridge3 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge10 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13434093466227808933329 : Int) * (13434093466227808933329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (180474867259344706161514993966732496767022241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E2AtanP1 * (q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (180474867259344706161514993966732496767022241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180474867259344706161514993966732496767022241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (180474867259344706161514993966732496767022241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E2AtanP1 * (q11EdgeS004G019082E2AtanDown ^ 2)) = q11EdgeS004G019082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2AtanDown ^ 2) 1 q11EdgeS004G019082E2AtanP1 q11EdgeS004G019082E2AtanP2 q11EdgeS004G019082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f0f2f402006384f : q11EdgeS004G019082E2AtanP3 = N3.frac (2424516235067093831489142704227688120953920812694753583745829170289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanP3_exact : (q11EdgeS004G019082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G019082E2AtanP3 = N3.frac (2424516235067093831489142704227688120953920812694753583745829170289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f0f2f402006384f
  have hBridge2 : q11EdgeS004G019082E2AtanP2 = N3.frac (180474867259344706161514993966732496767022241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2cb3666ac17f0849
  have hBridge3 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge10 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180474867259344706161514993966732496767022241 : Int) * (13434093466227808933329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2424516235067093831489142704227688120953920812694753583745829170289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E2AtanP2 * (q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (2424516235067093831489142704227688120953920812694753583745829170289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2424516235067093831489142704227688120953920812694753583745829170289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2424516235067093831489142704227688120953920812694753583745829170289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E2AtanP2 * (q11EdgeS004G019082E2AtanDown ^ 2)) = q11EdgeS004G019082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2AtanDown ^ 2) 2 q11EdgeS004G019082E2AtanP2 q11EdgeS004G019082E2AtanP3 q11EdgeS004G019082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7677820eaed5365d : q11EdgeS004G019082E2AtanP4 = N3.frac (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanP4_exact : (q11EdgeS004G019082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G019082E2AtanP4 = N3.frac (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7677820eaed5365d
  have hBridge2 : q11EdgeS004G019082E2AtanP3 = N3.frac (2424516235067093831489142704227688120953920812694753583745829170289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f0f2f402006384f
  have hBridge3 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge10 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2424516235067093831489142704227688120953920812694753583745829170289 : Int) * (13434093466227808933329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E2AtanP3 * (q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E2AtanP3 * (q11EdgeS004G019082E2AtanDown ^ 2)) = q11EdgeS004G019082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2AtanDown ^ 2) 3 q11EdgeS004G019082E2AtanP3 q11EdgeS004G019082E2AtanP4 q11EdgeS004G019082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98c5a838e1b5c2c6 : q11EdgeS004G019082E2AtanP5 = N3.frac (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanP5_exact : (q11EdgeS004G019082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G019082E2AtanP5 = N3.frac (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98c5a838e1b5c2c6
  have hBridge2 : q11EdgeS004G019082E2AtanP4 = N3.frac (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7677820eaed5365d
  have hBridge3 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge10 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32571177712278091770566674723306252833087657446486196006180252077319293647210190188662081 : Int) * (13434093466227808933329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E2AtanP4 * (q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E2AtanP4 * (q11EdgeS004G019082E2AtanDown ^ 2)) = q11EdgeS004G019082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2AtanDown ^ 2) 4 q11EdgeS004G019082E2AtanP4 q11EdgeS004G019082E2AtanP5 q11EdgeS004G019082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_afa16c37912a8d70 : q11EdgeS004G019082E2AtanP6 = N3.frac (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanP6_exact : (q11EdgeS004G019082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G019082E2AtanP6 = N3.frac (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_afa16c37912a8d70
  have hBridge2 : q11EdgeS004G019082E2AtanP5 = N3.frac (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98c5a838e1b5c2c6
  have hBridge3 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115905536823 : Int) * (115905536823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13434093466227808933329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082E2AtanDown ^ 2) = (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanDown) := pow_two q11EdgeS004G019082E2AtanDown
  have hBridge10 : (q11EdgeS004G019082E2AtanDown ^ 2) = N3.frac (13434093466227808933329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (437564245691859945881821506570584256268517791181188133946260784261438792699160169861645249107601075942239397649 : Int) * (13434093466227808933329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082E2AtanP5 * (q11EdgeS004G019082E2AtanDown ^ 2)) = N3.frac (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082E2AtanP5 * (q11EdgeS004G019082E2AtanDown ^ 2)) = q11EdgeS004G019082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082E2AtanDown ^ 2) 5 q11EdgeS004G019082E2AtanP5 q11EdgeS004G019082E2AtanP6 q11EdgeS004G019082E2AtanP5_exact hBridge19
def q11EdgeS004G019082E2AtanSeries : QI := ⟨((1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Rat) / (5005 * 2 ^ 520)), ((1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G019082E2AtanShifted : QI := ⟨((1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Rat) / (5005 * 2 ^ 520)), ((1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G019082E2AtanPositive : QI := ⟨((1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Rat) / (5005 * 2 ^ 520)), ((1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G019082E2AtanValue : QI := ⟨((115479046437 : Rat) / 1099511627776), ((115479046439 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d8baff914c046ae1 : q11EdgeS004G019082E2AtanSeries.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfb811b1675642f2 : q11EdgeS004G019082E2AtanSeries.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanSeries_exact : atser q11EdgeS004G019082E2AtanRatio = q11EdgeS004G019082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082E2AtanRatio q11EdgeS004G019082E2AtanDown q11EdgeS004G019082E2AtanUp q11EdgeS004G019082E2AtanH0 q11EdgeS004G019082E2AtanP6 q11EdgeS004G019082E2AtanSeries
    q11EdgeS004G019082E2AtanDown_exact q11EdgeS004G019082E2AtanUp_exact q11EdgeS004G019082E2AtanH0_exact q11EdgeS004G019082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E2AtanDown = N3.frac (115905536823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082E2AtanUp = N3.frac (14488192103) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G019082E2AtanH0 = N3.frac (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f7e14257e2dc72c
  have hBridge7 : q11EdgeS004G019082E2AtanP6 = N3.frac (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_afa16c37912a8d70
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115905536823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115905536823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (115905536823 : Int) * (990508031598018759845396135190635323340359290326555293534002421152814326055243986731994755383745908326829414401649154975917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (114805365129861410903105355534360068594190525086994702269450891427498674978678010236414541552373638873250909009769872643987981521691691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanH0) = N3.frac (114805365129861410903105355534360068594190525086994702269450891427498674978678010236414541552373638873250909009769872643987981521691691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115905536823 : Int) * (5878278974103915392432063007487559448642780964280803752177040428743800165429377504057395796136669802958411175620660942227978160343521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (681325080088868028946010974440205446389067426428572147009992525828924237707128205902492320354604182987388280853475236719002798324535771594973783 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanP6) = N3.frac (681325080088868028946010974440205446389067426428572147009992525828924237707128205902492320354604182987388280853475236719002798324535771594973783) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (681325080088868028946010974440205446389067426428572147009992525828924237707128205902492320354604182987388280853475236719002798324535771594973783 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (681325080088868028946010974440205446389067426428572147009992525828924237707128205902492320354604182987388280853475236719002798324535771594973783 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanP6) / (13 : Rat)) = N3.frac (681325080088868028946010974440205446389067426428572147009992525828924237707128205902492320354604182987388280853475236719002798324535771594973783) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((114805365129861410903105355534360068594190525086994702269450891427498674978678010236414541552373638873250909009769872643987981521691691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (681325080088868028946010974440205446389067426428572147009992525828924237707128205902492320354604182987388280853475236719002798324535771594973783 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanH0) - ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanP6) / (13 : Rat))) = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((114805365129861410903105355534360068594190525086994702269450891427498674978678010236414541552373638873250909009769872643987981521691691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (681325080088868028946010974440205446389067426428572147009992525828924237707128205902492320354604182987388280853475236719002798324535771594973783 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1804285211765330476759655342935094040953450955143734260547436972214162009251840984150319362354620465922699438422430482384644878564476859104055314765784077493463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanH0) + ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanP6) / (13 : Rat))) = N3.frac (1804285211765330476759655342935094040953450955143734260547436972214162009251840984150319362354620465922699438422430482384644878564476859104055314765784077493463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14488192103 : Int) * 1099511627776 - (115905536823 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G019082E2AtanUp - q11EdgeS004G019082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1804285211765330476759655342935094040953450955143734260547436972214162009251840984150319362354620465922699438422430482384644878564476859104055314765784077493463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanH0) + ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G019082E2AtanUp - q11EdgeS004G019082E2AtanDown)) = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082E2AtanSeries.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8baff914c046ae1
  have hBridge52 : q11EdgeS004G019082E2AtanSeries.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfb811b1675642f2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanH0) - ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanP6) / (13 : Rat))) = q11EdgeS004G019082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanH0) + ((q11EdgeS004G019082E2AtanDown * q11EdgeS004G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G019082E2AtanUp - q11EdgeS004G019082E2AtanDown)) = q11EdgeS004G019082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_715fcea6d9346e18 : q11EdgeS004G019082E2AtanShifted.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8272cd1c3fff702 : q11EdgeS004G019082E2AtanShifted.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanShifted_exact : atanS q11EdgeS004G019082E2AtanReduced = q11EdgeS004G019082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082E2AtanReduced q11EdgeS004G019082E2AtanRatio q11EdgeS004G019082E2AtanIndex q11EdgeS004G019082E2AtanSeries q11EdgeS004G019082E2AtanShifted
    q11EdgeS004G019082E2AtanIndex_exact q11EdgeS004G019082E2AtanRatio_exact q11EdgeS004G019082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E2AtanSeries.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8baff914c046ae1
  have hBridge5 : q11EdgeS004G019082E2AtanSeries.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfb811b1675642f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G019082E2AtanSeries.lo) = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G019082E2AtanSeries.hi) = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G019082E2AtanShifted.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_715fcea6d9346e18
  have hBridge17 : q11EdgeS004G019082E2AtanShifted.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8272cd1c3fff702
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G019082E2AtanSeries.lo) = q11EdgeS004G019082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G019082E2AtanSeries.hi) = q11EdgeS004G019082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G019082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3c60a27166a79c15 : q11EdgeS004G019082E2AtanPositive.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4aa2439d11da917 : q11EdgeS004G019082E2AtanPositive.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082E2AtanPositive_exact : atanP q11EdgeS004G019082E2AtanMagnitude = q11EdgeS004G019082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082E2AtanMagnitude q11EdgeS004G019082E2AtanReduced q11EdgeS004G019082E2AtanShifted q11EdgeS004G019082E2AtanPositive
    q11EdgeS004G019082E2AtanReduced_exact q11EdgeS004G019082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E2AtanMagnitude = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt5 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (18453799792478747849 : Int) * 1 ≤ (1 : Int) * 175057792790000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156603992997521252151 rfl
  have hBridge8 : q11EdgeS004G019082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082E2AtanShifted.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_715fcea6d9346e18
  have hBridge10 : q11EdgeS004G019082E2AtanShifted.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8272cd1c3fff702
  have hBridge11 : q11EdgeS004G019082E2AtanPositive.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c60a27166a79c15
  have hBridge12 : q11EdgeS004G019082E2AtanPositive.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4aa2439d11da917
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G019082E2AtanShifted.lo = q11EdgeS004G019082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G019082E2AtanShifted.hi = q11EdgeS004G019082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G019082E2AtanValue_exact : atanI q11EdgeS004G019082E2AtanArgument = q11EdgeS004G019082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082E2AtanArgument q11EdgeS004G019082E2AtanMagnitude q11EdgeS004G019082E2AtanPositive q11EdgeS004G019082E2AtanValue
    q11EdgeS004G019082E2AtanMagnitude_exact q11EdgeS004G019082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E2AtanArgument = N3.frac (18453799792478747849) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (18453799792478747849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18453799792478747849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082E2AtanPositive.lo = N3.frac (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c60a27166a79c15
  have hBridge10 : q11EdgeS004G019082E2AtanPositive.hi = N3.frac (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4aa2439d11da917
  have hInt11 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (115479046437 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) ≤ (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3170416931044439776704967376043201576245571795904240362018800215839958137615182323210417102842309663438893664576268110897089678495488478458540145464013978861568 rfl
  have hInt13 : (1804285211764805856447986914552805612503131996950014678629086971660964315006952712487284873636075546836026393201530193408387702632203226949345422221655947680553 : Int) * 1099511627776 < ((115479046437 : Int)+1) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14008739213432411035037239373657984949971190042704381424990844590771863678837451947226288397912980360391790354680912736340808096473802422682426360334501451661311 rfl
  have hBridge14 : (rdn q11EdgeS004G019082E2AtanPositive.lo) = N3.frac (115479046437) 1099511627776 := root129_rdn_cert (115479046437 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt16 : ((115479046439 : Int)-1) * ((5005 * 2 ^ 520 : Nat) : Int) < (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3747243063891345913702595749382308446214682051035426194355697496967008881089527581765649406004400842573827893049584236192081301564416694702906066767322418249727 rfl
  have hInt17 : (1804285211780954828253986884053158935088565752504005994251475152824212089834765969703112289283322597968532215738085416174907518712068576222330152633742059824343 : Int) * 1099511627776 ≤ (115479046439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13431913080585504898039611000318878080002079787573195592653947309644812935363106688671056094750889181256856126207596611045816473404874206438060439031193012273152 rfl
  have hBridge18 : (rup q11EdgeS004G019082E2AtanPositive.hi) = N3.frac (115479046439) 1099511627776 := root129_rup_cert (115479046439 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082E2AtanValue.lo = N3.frac (115479046437) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082E2AtanValue.hi = N3.frac (115479046439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (115479046437 : Int) * 1099511627776 = (115479046437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082E2AtanPositive.lo) = q11EdgeS004G019082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (115479046439 : Int) * 1099511627776 = (115479046439 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082E2AtanPositive.hi) = q11EdgeS004G019082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082E2 : EV := ⟨⟨((-5924446979 : Rat) / 274877906944), ((-23697787913 : Rat) / 1099511627776)⟩, ⟨((-580619428269 : Rat) / 2199023255552), ((-580619428267 : Rat) / 2199023255552)⟩, ⟨((115479046437 : Rat) / 1099511627776), ((115479046439 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082E2AtU_exact : edge q11EdgeS004G019082E2U q11EdgeS004G019082Y = q11EdgeS004G019082E2 := by
  refine q11Edge082_exact q11EdgeS004G019082E2U q11EdgeS004G019082Y q11EdgeS004G019082E2LogArgument q11EdgeS004G019082E2AtanArgument q11EdgeS004G019082E2LogValue q11EdgeS004G019082E2AtanValue q11EdgeS004G019082E2
    q11EdgeS004G019082E2LogArgument_exact q11EdgeS004G019082E2AtanArgument_exact q11EdgeS004G019082E2LogValue_exact q11EdgeS004G019082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082E2U = N3.frac (18453799792478747849) (229218770443457005000) := rfl
  have hBridge5 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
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
  have hInt17 : 0 < (229218770443457005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229218770443457004999 rfl
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (18453799792478747849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18453799792478747849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082E2LogValue.lo = N3.frac (-580619428269) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G019082E2LogValue.hi = N3.frac (-580619428267) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-580619428269 : Int) * (2199023255552 : Int) = (-580619428269 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.lo) = N3.frac (-580619428269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-580619428267 : Int) * (2199023255552 : Int) = (-580619428267 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.hi) = N3.frac (-580619428267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082E2AtanValue.lo = N3.frac (115479046437) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082E2AtanValue.hi = N3.frac (115479046439) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-580619428269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2779642683821 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2779642683821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18453799792478747849 : Int) * (-2779642683821 : Int) * (504057406814197377872439541760000 : Int) = (-51294969581861039521099890851029 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.lo) - (1 : Rat))) = N3.frac (-51294969581861039521099890851029) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (115479046437 : Int) * (393794849073591701462843392 : Int) = (31586729660554896545671875 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.lo) = N3.frac (31586729660554896545671875) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51294969581861039521099890851029 : Int) * 393794849073591701462843392 + (31586729660554896545671875 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (-10863955616350771942639890851029 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.lo)) = N3.frac (-10863955616350771942639890851029) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-580619428267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2779642683819 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2779642683819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (18453799792478747849 : Int) * (-2779642683819 : Int) * (504057406814197377872439541760000 : Int) = (-51294969581824131921514933355331 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.hi) - (1 : Rat))) = N3.frac (-51294969581824131921514933355331) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (115479046439 : Int) * (393794849073591701462843392 : Int) = (31586729661101952148140625 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.hi) = N3.frac (31586729661101952148140625) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-51294969581824131921514933355331 : Int) * 393794849073591701462843392 + (31586729661101952148140625 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (-10863955615613633171894933355331 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.hi)) = N3.frac (-10863955615613633171894933355331) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-23697787916 : Int) * 504057406814197377872439541760000 ≤ (-10863955616350771942639890851029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351728058938247469954839657578496 rfl
  have hInt80 : (-10863955616350771942639890851029 : Int) * 1099511627776 < ((-23697787916 : Int)+1) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152329347875949907917599884181503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.lo))) = N3.frac (-23697787916) 1099511627776 := root129_rdn_cert (-23697787916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-23697787913 : Int)-1) * 504057406814197377872439541760000 < (-10863955615613633171894933355331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154105895028440618448801071366143 rfl
  have hInt84 : (-10863955615613633171894933355331 : Int) * 1099511627776 ≤ (-23697787913 : Int) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349951511785756759423638470393856 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.hi))) = N3.frac (-23697787913) 1099511627776 := root129_rup_cert (-23697787913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082E2.g.lo = N3.frac (-5924446979) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-23697787916 : Int) * 274877906944 = (-5924446979 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.lo))) = q11EdgeS004G019082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082E2.g.hi = N3.frac (-23697787913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-23697787913 : Int) * 1099511627776 = (-23697787913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082E2AtanValue.hi))) = q11EdgeS004G019082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082E2.l.lo = N3.frac (-580619428269) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-580619428269 : Int) * 2199023255552 = (-580619428269 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.lo) = q11EdgeS004G019082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082E2.l.hi = N3.frac (-580619428267) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-580619428267 : Int) * 2199023255552 = (-580619428267 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082E2LogValue.hi) = q11EdgeS004G019082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082E2.a.lo = N3.frac (115479046437) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (115479046437 : Int) * 1099511627776 = (115479046437 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082E2AtanValue.lo = q11EdgeS004G019082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082E2.a.hi = N3.frac (115479046439) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (115479046439 : Int) * 1099511627776 = (115479046439 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082E2AtanValue.hi = q11EdgeS004G019082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082E2_exact : edge (q11EdgeS004G019082X - 2) q11EdgeS004G019082Y = q11EdgeS004G019082E2 := by
  rw [q11EdgeS004G019082E2U_exact]
  exact q11EdgeS004G019082E2AtU_exact

end Li2Lean.P0.Q11Data
end
